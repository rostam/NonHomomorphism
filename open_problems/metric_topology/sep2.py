"""Faster rho(G,H) with certified bounds.

Column generation as in sep.py, but columns come from a local-search heuristic for
weighted Max-H-Col.  When the heuristic finds nothing better, a time-limited MILP is run;
its dual bound LB is a rigorous lower bound on min_f loss_w(f), hence on rho
(because rho = max_w min_f loss_w(f) / w(E)).  Returns (lower, upper).
"""
import random
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from sep import circ, edge_orbits


def _milp(nG, EG, we, nH, adjH, vt, tlim):
    nx = nG * nH; ne = len(EG)
    X = lambda v, a: v * nH + a
    A = lil_matrix((nG + 2 * ne * nH, nx + ne)); lo = []; hi = []; r = 0
    for v in range(nG):
        for a in range(nH):
            A[r, X(v, a)] = 1
        lo.append(1); hi.append(1); r += 1
    for k, (u, v) in enumerate(EG):
        for (s, t) in ((u, v), (v, u)):
            for a in range(nH):
                A[r, nx + k] = 1; A[r, X(s, a)] = -1
                for b in adjH[a]:
                    A[r, X(t, b)] = 1
                lo.append(0); hi.append(np.inf); r += 1
    c = np.concatenate([np.zeros(nx), np.asarray(we, float)])
    integ = np.concatenate([np.ones(nx), np.zeros(ne)])
    lb = np.zeros(nx + ne); ub = np.ones(nx + ne)
    if vt:
        lb[X(0, 0)] = 1
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ,
               bounds=Bounds(lb, ub), options={"disp": False, "time_limit": tlim})
    f = None
    if res.x is not None:
        x = np.round(res.x[:nx]).reshape(nG, nH)
        f = [int(np.argmax(x[v])) for v in range(nG)]
    dual = getattr(res, "mip_dual_bound", None)
    if dual is None or not np.isfinite(dual):
        dual = res.fun if res.status == 0 else 0.0
    return f, float(dual), res.status == 0


def _local_search(nG, nbrs, nH, adjM, f, iters):
    # nbrs[v] = list of (u, weight); adjM[a][b] = 1 if ab in E(H)
    f = list(f)
    def cost_at(v, a):
        return sum(w for u, w in nbrs[v] if not adjM[a][f[u]])
    improved = True; it = 0
    while improved and it < iters:
        improved = False; it += 1
        order = list(range(nG)); random.shuffle(order)
        for v in order:
            cur = cost_at(v, f[v])
            best_a, best = f[v], cur
            for a in range(nH):
                cst = cost_at(v, a)
                if cst < best - 1e-12:
                    best, best_a = cst, a
            if best_a != f[v]:
                f[v] = best_a; improved = True
    return f


def loss(f, EG, we, adjM):
    return sum(we[k] for k, (u, v) in enumerate(EG) if not adjM[f[u]][f[v]])


def rho_bounds(G, H, vt=True, tol=1e-9, restarts=60, tlim=120, maxit=400, log=None, seeds=()):
    nG, EG, gens = G; nH, EH, _ = H
    adjH = [set() for _ in range(nH)]
    adjM = [[0] * nH for _ in range(nH)]
    for a, b in EH:
        adjH[a].add(b); adjH[b].add(a); adjM[a][b] = adjM[b][a] = 1
    orb, no = edge_orbits(nG, EG, gens)
    N = [orb.count(o) for o in range(no)]
    def bvec(f):
        b = [0] * no
        for k, (u, v) in enumerate(EG):
            if not adjM[f[u]][f[v]]:
                b[orb[k]] += 1
        return b
    pool = [bvec(f) for f in seeds]
    pool_maps = list(seeds)
    w = [1.0 / len(EG)] * no; t = float("inf"); lower = 0.0
    def master():
        cvec = np.zeros(no + 1); cvec[-1] = -1
        Aub = [[-bb[o] for o in range(no)] + [1] for bb in pool]
        res = linprog(cvec, A_ub=Aub, b_ub=np.zeros(len(pool)), A_eq=[N + [0]], b_eq=[1],
                      bounds=[(0, None)] * no + [(None, None)], method="highs")
        return list(res.x[:no]), res.x[-1]
    if pool:
        w, t = master()
    for it in range(maxit):
        we = [w[orb[k]] for k in range(len(EG))]
        nbrs = [[] for _ in range(nG)]
        for k, (u, v) in enumerate(EG):
            nbrs[u].append((v, we[k])); nbrs[v].append((u, we[k]))
        best_f, best_val = None, float("inf")
        starts = [list(f) for f in pool_maps[-10:]] + \
                 [[random.randrange(nH) for _ in range(nG)] for _ in range(restarts)]
        for f0 in starts:
            f = _local_search(nG, nbrs, nH, adjM, f0, 50)
            val = loss(f, EG, we, adjM)
            if val < best_val:
                best_val, best_f = val, f
        exact = False
        if best_val >= t - tol:
            # heuristic stuck: certify with MILP
            f, dual, exact = _milp(nG, EG, we, nH, [adjH[a] for a in range(nH)], vt, tlim)
            lower = max(lower, dual)
            if f is not None and loss(f, EG, we, adjM) < best_val - 1e-12:
                best_f, best_val = f, loss(f, EG, we, adjM)
            if log:
                log(it, lower, t, "milp", exact)
            if best_val >= t - tol and (exact or dual >= t - 1e-7):
                return lower, t, dict(w=w, orbits=N, pool=len(pool))
            if best_val >= t - tol:   # MILP timed out without improving: stop with a gap
                return lower, t, dict(w=w, orbits=N, pool=len(pool), gap=True)
        pool.append(bvec(best_f)); pool_maps.append(best_f)
        w, t = master()
        if log:
            log(it, lower, t, "heur", False)
    return lower, t, dict(w=w, orbits=N, pool=len(pool), gap=True)


def floor_map(p, r, c=0):
    return [((i + c) * r) // p % r for i in range(p)]


if __name__ == "__main__":
    import sys
    from fractions import Fraction as F
    for i in map(int, sys.argv[1:]):
        j = 2 * i; P, Q, R, S = 3 * j - 1, j, 3 * i - 1, i
        lg = lambda it, lo, hi, kind, ex: print(f"  it {it} [{kind}{'*' if ex else ''}] {lo:.5f} <= rho <= {hi:.5f}", flush=True)
        lo, hi, info = rho_bounds(circ(P, Q), circ(R, S), log=lg, seeds=[floor_map(P, R)])
        print(f"i={i}: {lo:.5f} <= d(K_{P}/{Q}, K_{R}/{S}) <= {hi:.5f}   (frac ~ {F(hi).limit_denominator(2000)})  R-bound={(j-i)/(3*j-1):.4f} gap={info.get('gap', False)}", flush=True)
