"""Soft concentration parameter gamma_k(G,H) by mixed-integer programming.

    gamma_k(G,H) = min { gamma(G - S, H) : S a set of at most k edges of G }.

gamma_0 is the concentration parameter of the paper; gamma_k is finite exactly
when k >= |G,H|.  `pareto(G, H)` returns the whole trade-off curve k -> gamma_k
from k = |G,H| up to the first k with gamma_k = pigeonhole bound of the next
level, and `nhf(G, H)` returns |G,H|.

Requires scipy >= 1.9 (HiGHS).  Graph generators come from ../benchmarks.
"""
from __future__ import annotations

import math
import os
import sys

import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, milp

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "benchmarks"))
from instances import (Graph, cartesian, complete, cycle, hypercube, petersen,  # noqa: E402
                       random_regular)


class Model:
    """Variables x[v,a] (v -> a), d[e] (edge e deleted), y[e,j] (edge e lies on H-edge j), M."""

    def __init__(self, g: Graph, h: Graph):
        self.g, self.h = g, h
        self.nx = g.n * h.n
        self.nd = g.m
        self.ny = g.m * h.m
        self.N = self.nx + self.nd + self.ny + 1
        hadj = {(a, b) for a, b in h.edges} | {(b, a) for a, b in h.edges}
        rows, cols, vals, lb, ub = [], [], [], [], []
        r = 0

        def add(terms, lo, hi):
            nonlocal r
            for c, v in terms:
                rows.append(r); cols.append(c); vals.append(v)
            lb.append(lo); ub.append(hi); r += 1

        X = lambda v, a: v * h.n + a
        D = lambda e: self.nx + e
        Y = lambda e, j: self.nx + self.nd + e * h.m + j
        Mv = self.N - 1
        for v in range(g.n):
            add([(X(v, a), 1) for a in range(h.n)], 1, 1)
        for e, (u, v) in enumerate(g.edges):
            for a in range(h.n):
                for b in range(h.n):
                    if (a, b) not in hadj:           # kept edges must map to edges
                        add([(X(u, a), 1), (X(v, b), 1), (D(e), -1)], -np.inf, 1)
            for j, (a, b) in enumerate(h.edges):     # y >= x_ua + x_vb - 1 - d  (both orientations)
                add([(X(u, a), 1), (X(v, b), 1), (D(e), -1), (Y(e, j), -1)], -np.inf, 1)
                add([(X(u, b), 1), (X(v, a), 1), (D(e), -1), (Y(e, j), -1)], -np.inf, 1)
        for j in range(h.m):
            add([(Y(e, j), 1) for e in range(g.m)] + [(Mv, -1)], -np.inf, 0)
        self.budget_row = r
        add([(D(e), 1) for e in range(g.m)], 0, 0)   # sum d <= k, set per solve
        self.A = sp.csr_matrix((vals, (rows, cols)), shape=(r, self.N))
        self.lb, self.ub = np.array(lb, dtype=float), np.array(ub, dtype=float)
        self.integrality = np.zeros(self.N)
        self.integrality[: self.nx + self.nd] = 1
        self.lo = np.zeros(self.N)
        self.hi = np.ones(self.N)
        self.hi[Mv] = g.m

    def solve(self, objective: str, k: int | None, time_limit: float = 120):
        c = np.zeros(self.N)
        ub = self.ub.copy()
        if objective == "deletions":                 # |G,H|
            c[self.nx:self.nx + self.nd] = 1
            ub[self.budget_row] = self.g.m
        else:                                        # gamma_k
            c[-1] = 1
            ub[self.budget_row] = k
        res = milp(c, constraints=LinearConstraint(self.A, self.lb, ub),
                   integrality=self.integrality, bounds=Bounds(self.lo, self.hi),
                   options={"time_limit": time_limit, "disp": False})
        if res.x is None:
            return None, False
        return int(round(res.fun)), res.status == 0


def nhf(g: Graph, h: Graph, time_limit: float = 120) -> int:
    val, ok = Model(g, h).solve("deletions", None, time_limit)
    assert ok
    return val


def pareto(g: Graph, h: Graph, extra: int = 4, time_limit: float = 120):
    """List of (k, gamma_k, proved) for k = |G,H|, ..., |G,H| + extra."""
    mdl = Model(g, h)
    k0, ok = mdl.solve("deletions", None, time_limit)
    assert ok
    out = []
    for k in range(k0, k0 + extra + 1):
        val, ok = mdl.solve("load", k, time_limit)
        out.append((k, val, ok))
    return k0, out


def pigeonhole(g: Graph, h: Graph, k: int) -> int:
    return max(0, math.ceil((g.m - k) / h.m))


if __name__ == "__main__":
    P = petersen()
    cases = [
        ("P", "K3", P, complete(3)),
        ("P", "C5", P, cycle(5)),
        ("P", "K2", P, complete(2)),
        ("K6", "K3", complete(6), complete(3)),
        ("K7", "K3", complete(7), complete(3)),
        ("K8", "K3", complete(8), complete(3)),
        ("C8", "K3", cycle(8), complete(3)),
        ("C11", "K3", cycle(11), complete(3)),
        ("C7", "C5", cycle(7), cycle(5)),
        ("Q4", "K3", hypercube(4), complete(3)),
        ("K4", "K3", complete(4), complete(3)),
        ("K33", "K3", Graph(6, [(i, 3 + j) for i in range(3) for j in range(3)]), complete(3)),
        ("cubic20", "K3", random_regular(20, 3, 7), complete(3)),
    ]
    print("| G | H | \\|G,H\\| | k: gamma_k (pigeonhole) |")
    print("|---|---|---|---|")
    for gn, hn, g, h in cases:
        k0, front = pareto(g, h, extra=3)
        cells = ", ".join(f"{k}: {v}{'' if ok else '?'} ({pigeonhole(g, h, k)})" for k, v, ok in front)
        print(f"| {gn} | {hn} | {k0} | {cells} |", flush=True)
