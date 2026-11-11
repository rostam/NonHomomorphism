"""Run general-purpose solvers on the certified instances of instances.py.

Three kinds of solver are run on every instance:

  milp    exact branch and bound (HiGHS through scipy.optimize.milp) on the
          textbook node formulation, with a time limit;
  sdp     the Goemans-Williamson (k = 2) or Frieze-Jerrum (k >= 3) semidefinite
          relaxation, solved with cvxpy; gives a lower bound on |G, K_k|;
  sa      simulated annealing, and plain 1-flip descent, from random starts.

Usage:  python run_bench.py [--time-limit 60] [--seeds 10] [--jobs 6] [--only REGEX]
Writes results.csv and instances/ (Rudy format plus manifest.csv).
"""
from __future__ import annotations

import argparse
import csv
import math
import os
import random
import re
import statistics
import time
from multiprocessing import Pool

import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, milp

from instances import Instance, certified, controls, write_rudy

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------- helpers

def violations(edges, col) -> int:
    return sum(1 for u, v in edges if col[u] == col[v])


# ---------------------------------------------------------------------- MILP

def solve_milp(inst: Instance, time_limit: float) -> dict:
    g, k = inst.graph, inst.k
    n, m = g.n, g.m
    rows, cols, vals, lb, ub = [], [], [], [], []
    r = 0
    if k == 2:
        nx = n
        for e, (u, v) in enumerate(g.edges):
            # z_e >= x_u + x_v - 1   and   z_e >= 1 - x_u - x_v
            rows += [r, r, r]; cols += [u, v, nx + e]; vals += [1, 1, -1]; lb.append(-np.inf); ub.append(1); r += 1
            rows += [r, r, r]; cols += [u, v, nx + e]; vals += [-1, -1, -1]; lb.append(-np.inf); ub.append(-1); r += 1
        lo = np.zeros(nx + m); hi = np.ones(nx + m)
        hi[0] = 0                                   # symmetry: vertex 0 on side 0
    else:
        nx = n * k
        for v in range(n):
            for c in range(k):
                rows.append(r); cols.append(v * k + c); vals.append(1)
            lb.append(1); ub.append(1); r += 1
        for e, (u, v) in enumerate(g.edges):
            for c in range(k):
                rows += [r, r, r]; cols += [u * k + c, v * k + c, nx + e]; vals += [1, 1, -1]
                lb.append(-np.inf); ub.append(1); r += 1
        lo = np.zeros(nx + m); hi = np.ones(nx + m)
        lo[0] = 1                                   # symmetry: vertex 0 gets colour 0
    A = sp.csr_matrix((vals, (rows, cols)), shape=(r, nx + m))
    cost = np.concatenate([np.zeros(nx), np.ones(m)])
    integrality = np.concatenate([np.ones(nx), np.zeros(m)])
    t0 = time.time()
    res = milp(cost, constraints=LinearConstraint(A, np.array(lb), np.array(ub)),
               integrality=integrality, bounds=Bounds(lo, hi),
               options={"time_limit": time_limit, "disp": False})
    dt = time.time() - t0
    best = None
    if res.x is not None:
        x = res.x[:nx]
        col = [int(round(x[v])) for v in range(n)] if k == 2 else \
              [int(np.argmax(x[v * k:(v + 1) * k])) for v in range(n)]
        best = violations(g.edges, col)
    bound = getattr(res, "mip_dual_bound", None)
    bound = None if bound is None or not np.isfinite(bound) else int(math.ceil(bound - 1e-6))
    return {"milp_best": best, "milp_bound": bound,
            "milp_proved": int(res.status == 0), "milp_time": round(dt, 2),
            "milp_nodes": getattr(res, "mip_node_count", None)}


# ----------------------------------------------------------------------- SDP

def solve_sdp(inst: Instance, max_n: int) -> dict:
    g, k = inst.graph, inst.k
    if g.n > max_n:
        return {"sdp_bound": None, "sdp_value": None, "sdp_time": None}
    try:
        import cvxpy as cp
    except ImportError:
        return {"sdp_bound": None, "sdp_value": None, "sdp_time": None}
    n = g.n
    X = cp.Variable((n, n), PSD=True)
    W = np.zeros((n, n))
    for u, v in g.edges:
        W[u, v] = W[v, u] = 0.5                     # sum_e X_uv = <W, X>
    cons = [cp.diag(X) == 1]
    if k == 2:
        cut = (g.m - cp.sum(cp.multiply(W, X))) / 2
    else:
        cons.append(X >= -1.0 / (k - 1))
        cut = (k - 1) / k * (g.m - cp.sum(cp.multiply(W, X)))
    prob = cp.Problem(cp.Maximize(cut), cons)
    t0 = time.time()
    try:
        prob.solve(solver=cp.CLARABEL if n <= 130 else cp.SCS,
                   **({} if n <= 130 else {"eps": 1e-6, "max_iters": 20000}))
    except Exception:
        return {"sdp_bound": None, "sdp_value": None, "sdp_time": None}
    dt = time.time() - t0
    val = float(prob.value)                         # upper bound on max-k-cut
    low = g.m - val                                 # lower bound on |G, K_k|
    return {"sdp_bound": int(math.ceil(low - 1e-3)), "sdp_value": round(low, 4),
            "sdp_time": round(dt, 2)}


# ------------------------------------------------------- annealing / descent

def anneal(adj, edges, k, seed, sweeps, t_hi=1.5, t_lo=0.05) -> int:
    rng = random.Random(seed)
    n = len(adj)
    col = [rng.randrange(k) for _ in range(n)]
    cnt = [[0] * k for _ in range(n)]
    for u, v in edges:
        cnt[u][col[v]] += 1
        cnt[v][col[u]] += 1
    cur = violations(edges, col)
    best = cur
    steps = sweeps * n
    ratio = (t_lo / t_hi) ** (1.0 / max(1, sweeps - 1))
    T = t_hi
    rnd, rr, exp = rng.random, rng.randrange, math.exp
    for s in range(steps):
        if s and s % n == 0:
            T *= ratio
        v = rr(n)
        old = col[v]
        new = rr(k - 1)
        if new >= old:
            new += 1
        d = cnt[v][new] - cnt[v][old]
        if d <= 0 or rnd() < exp(-d / T):
            col[v] = new
            for w in adj[v]:
                cw = cnt[w]
                cw[old] -= 1
                cw[new] += 1
            cur += d
            if cur < best:
                best = cur
    return best


def descent(adj, edges, k, seed) -> int:
    rng = random.Random(seed)
    n = len(adj)
    col = [rng.randrange(k) for _ in range(n)]
    improved = True
    while improved:
        improved = False
        order = list(range(n))
        rng.shuffle(order)
        for v in order:
            c = [0] * k
            for w in adj[v]:
                c[col[w]] += 1
            b = min(range(k), key=lambda i: c[i])
            if c[b] < c[col[v]]:
                col[v] = b
                improved = True
    return violations(edges, col)


def solve_heur(inst: Instance, seeds: int, sweeps: int) -> dict:
    g, k = inst.graph, inst.k
    adj = g.adj()
    t0 = time.time()
    sa = [anneal(adj, g.edges, k, s, sweeps) for s in range(seeds)]
    t_sa = (time.time() - t0) / seeds
    gd = [descent(adj, g.edges, k, s) for s in range(seeds)]
    target = inst.opt
    return {"sa_best": min(sa), "sa_median": statistics.median(sa),
            "sa_hits": None if target is None else sum(1 for x in sa if x == target),
            "sa_time": round(t_sa, 2),
            "descent_best": min(gd), "descent_median": statistics.median(gd),
            "descent_hits": None if target is None else sum(1 for x in gd if x == target)}


# ---------------------------------------------------------------------- main

def run_one(args):
    inst, time_limit, seeds, sweeps, sdp_max_n = args
    row = {"name": inst.name, "family": inst.family, "n": inst.graph.n, "m": inst.graph.m,
           "k": inst.k, "opt": inst.opt, "naive": inst.naive, "source": inst.source}
    row.update(solve_heur(inst, seeds, sweeps))
    row.update(solve_milp(inst, time_limit))
    row.update(solve_sdp(inst, sdp_max_n))
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--time-limit", type=float, default=60)
    ap.add_argument("--seeds", type=int, default=10)
    ap.add_argument("--sweeps", type=int, default=300)
    ap.add_argument("--sdp-max-n", type=int, default=260)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--only", default=None)
    ap.add_argument("--out", default=os.path.join(HERE, "results.csv"))
    a = ap.parse_args()

    insts = certified() + controls()
    os.makedirs(os.path.join(HERE, "instances"), exist_ok=True)
    with open(os.path.join(HERE, "instances", "manifest.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["file", "family", "n", "m", "k", "min_violations", "max_k_cut", "source"])
        for i in insts:
            fn = re.sub(r"[\[\]]", "_", i.name) + ".rud"
            write_rudy(i, os.path.join(HERE, "instances", fn))
            w.writerow([fn, i.family, i.graph.n, i.graph.m, i.k,
                        "" if i.opt is None else i.opt,
                        "" if i.opt is None else i.graph.m - i.opt, i.source])
    if a.only:
        insts = [i for i in insts if re.search(a.only, i.name)]

    jobs = [(i, a.time_limit, a.seeds, a.sweeps, a.sdp_max_n) for i in insts]
    rows = []
    with Pool(a.jobs) as pool:
        for row in pool.imap(run_one, jobs):
            rows.append(row)
            print(row, flush=True)
    with open(a.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    bad = [r for r in rows if r["opt"] is not None and
           (min(x for x in (r["sa_best"], r["milp_best"]) if x is not None) < r["opt"]
            or (r["milp_bound"] is not None and r["milp_bound"] > r["opt"])
            or (r["sdp_bound"] is not None and r["sdp_bound"] > r["opt"]))]
    print("CONTRADICTIONS WITH CERTIFIED OPTIMA:", [r["name"] for r in bad] or "none")


if __name__ == "__main__":
    main()
