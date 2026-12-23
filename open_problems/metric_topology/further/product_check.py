"""Exact rho by the game LP over all maps (tiny graphs): checks s(GxG', HxH') >= s(G,H) s(G',H')."""
import itertools, numpy as np
from scipy.optimize import linprog
def K(n): return n, [(i, j) for i in range(n) for j in range(i + 1, n)]
def C(n): return n, [(i, (i + 1) % n) for i in range(n)]
def tensor(A, B):
    (na, EA), (nb, EB) = A, B
    E = set()
    for a, b in EA:
        for c, d in EB:
            E.add(tuple(sorted((a * nb + c, b * nb + d)))); E.add(tuple(sorted((a * nb + d, b * nb + c))))
    return na * nb, sorted(E)
def rho(G, H):
    (n, E), (m, F) = G, H
    adj = np.zeros((m, m), bool)
    for a, b in F: adj[a, b] = adj[b, a] = True
    cols = set()
    for f in itertools.product(range(m), repeat=n):
        cols.add(tuple(int(not adj[f[u], f[v]]) for u, v in E))
    B = np.array(sorted(cols), float)          # rows: maps, cols: edges (1 = broken)
    k = len(E)                                  # max t s.t. B w >= t, sum w = 1
    res = linprog(np.r_[np.zeros(k), -1], A_ub=np.c_[-B, np.ones(len(B))], b_ub=np.zeros(len(B)),
                  A_eq=[np.r_[np.ones(k), 0]], b_eq=[1], bounds=[(0, None)] * k + [(None, None)], method="highs")
    return -res.fun
for (nG, G, nH, H) in [("K3", K(3), "K2", K(2)), ("C5", C(5), "K2", K(2))]:
    for (nG2, G2, nH2, H2) in [("K3", K(3), "K2", K(2)), ("K4", K(4), "K3", K(3))]:
        P, T = tensor(G, G2), tensor(H, H2)
        if P[0] > 12 or len(P[1]) == 0: continue
        if T[0] ** P[0] > 3e6: continue
        sp = 1 - rho(P, T); s1 = 1 - rho(G, H); s2 = 1 - rho(G2, H2)
        print(f"s({nG}x{nG2},{nH}x{nH2}) = {sp:.4f} >= {s1:.4f}*{s2:.4f} = {s1*s2:.4f}: {sp >= s1*s2 - 1e-9}", flush=True)
