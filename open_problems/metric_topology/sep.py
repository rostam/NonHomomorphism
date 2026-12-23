"""Exact rho(G,H) = max_w |G,H|_w / w(E(G))  (so s = 1 - rho, d = 1 - s(G,H) s(H,G)).

Method: rho is a max of a concave Aut(G)-invariant function, so an optimal weighting is
constant on the edge orbits of any group acting on G.  Column generation:
  master  : max t  s.t.  sum_o w_o b_o(f) >= t for f in pool,  sum_o w_o N_o = 1, w >= 0
  oracle  : min_f sum_e w_e [f breaks e]   (weighted Max-H-Col, a MILP)
b_o(f) = number of edges of orbit o broken by f.  Stops when oracle value >= t.
"""
from fractions import Fraction
from itertools import combinations
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix


def circ(p, q):
    """Circular clique K_{p/q}: Z_p, i~j iff q <= |i-j|_p <= p-q."""
    E = [(i, j) for i, j in combinations(range(p), 2) if q <= (j - i) <= p - q]
    gens = [[(i + 1) % p for i in range(p)], [(-i) % p for i in range(p)]]
    return p, E, gens


def complete(n):
    return circ(n, 1)


def edge_orbits(n, E, gens):
    idx = {frozenset(e): k for k, e in enumerate(E)}
    orb = [-1] * len(E)
    c = 0
    for k in range(len(E)):
        if orb[k] >= 0:
            continue
        stack = [k]; orb[k] = c
        while stack:
            a = stack.pop()
            u, v = E[a]
            for g in gens:
                b = idx[frozenset((g[u], g[v]))]
                if orb[b] < 0:
                    orb[b] = c; stack.append(b)
        c += 1
    return orb, c


def oracle(nG, EG, w, nH, EH, vt=False):
    """min over f: V(G)->V(H) of sum of w_e over edges e broken by f."""
    adj = [set() for _ in range(nH)]
    for a, b in EH:
        adj[a].add(b); adj[b].add(a)
    nx = nG * nH; ne = len(EG)
    X = lambda v, a: v * nH + a
    rows = []
    # sum_a x_{v,a} = 1
    A = lil_matrix((nG + 2 * ne * nH, nx + ne))
    lo = []; hi = []
    r = 0
    for v in range(nG):
        for a in range(nH):
            A[r, X(v, a)] = 1
        lo.append(1); hi.append(1); r += 1
    # y_e >= x_{u,a} - sum_{b in N(a)} x_{v,b}   (both orientations)
    for k, (u, v) in enumerate(EG):
        for (s, t) in ((u, v), (v, u)):
            for a in range(nH):
                A[r, nx + k] = 1
                A[r, X(s, a)] = -1
                for b in adj[a]:
                    A[r, X(t, b)] = 1
                lo.append(0); hi.append(np.inf); r += 1
    c = np.concatenate([np.zeros(nx), np.asarray(w, float)])
    integ = np.concatenate([np.ones(nx), np.zeros(ne)])
    # symmetry breaking: vertex 0 of G gets colour 0 only if H is vertex-transitive (caller decides)
    lb = np.zeros(nx + ne); ub = np.ones(nx + ne)
    if vt:  # H vertex-transitive: WLOG vertex 0 of G maps to vertex 0 of H
        lb[X(0, 0)] = 1
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ,
               bounds=Bounds(lb, ub), options={"disp": False})
    x = np.round(res.x[:nx]).reshape(nG, nH)
    f = [int(np.argmax(x[v])) for v in range(nG)]
    return f


def broken_vec(f, EG, orb, no, adjH):
    b = [0] * no
    for k, (u, v) in enumerate(EG):
        if f[v] not in adjH[f[u]]:
            b[orb[k]] += 1
    return b


def rho(G, H, tol=1e-9, maxit=500, vt=True, log=None):
    nG, EG, gens = G
    nH, EH, _ = H
    if not EG:
        return Fraction(0), None
    adjH = [set() for _ in range(nH)]
    for a, b in EH:
        adjH[a].add(b); adjH[b].add(a)
    orb, no = edge_orbits(nG, EG, gens)
    N = [orb.count(o) for o in range(no)]
    pool = []
    # start with a greedy pool from uniform weights
    w = [1.0 / len(EG)] * no
    t = 0.0
    best_lo = 0.0
    for it in range(maxit):
        we = [w[orb[k]] for k in range(len(EG))]
        f = oracle(nG, EG, we, nH, EH, vt)
        b = broken_vec(f, EG, orb, no, adjH)
        val = sum(w[o] * b[o] for o in range(no))
        best_lo = max(best_lo, val)
        if log is not None:
            log(it, best_lo, t if pool else float('nan'))
        if pool and val >= t - tol:
            break
        pool.append(b)
        # master: variables w_0..w_{no-1}, t ; maximise t
        cvec = np.zeros(no + 1); cvec[-1] = -1
        Aub = [[-bb[o] for o in range(no)] + [1] for bb in pool]
        res = linprog(cvec, A_ub=Aub, b_ub=np.zeros(len(pool)),
                      A_eq=[N + [0]], b_eq=[1], bounds=[(0, None)] * no + [(None, None)],
                      method="highs")
        w = list(res.x[:no]); t = res.x[-1]
    return Fraction(t).limit_denominator(10000), dict(w=w, orbits=N, pool=len(pool))


if __name__ == "__main__":
    # sanity: known values
    print("rho(K5,K3) =", rho(complete(5), complete(3))[0], " expect", Fraction(1) - Fraction(8, 10))
    print("rho(C7,K2) =", rho(circ(7, 3), complete(2))[0], " expect 1/7")
    print("rho(K4,C5) =", rho(complete(4), circ(5, 2))[0], " expect 1 - t(4,2)/6 = 1/3")
