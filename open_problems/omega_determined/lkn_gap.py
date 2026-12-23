"""ex(L(K_n), K_{r+1}) by ILP (min edge transversal of all K_{r+1}), compared with the
star bound n*t(n-1,r) and the paper's max r-cut of L(K_n) (Thm triangular_r)."""
import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def turan(n, r):
    q, s = divmod(n, r); return (n * n - s * (q + 1) ** 2 - (r - s) * q * q) // 2
def lkn(n):
    V = list(itertools.combinations(range(n), 2))
    E = [(i, j) for i in range(len(V)) for j in range(i + 1, len(V)) if set(V[i]) & set(V[j])]
    return len(V), E
def ex(nv, E, r):
    adj = [set() for _ in range(nv)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    idx = {e: k for k, e in enumerate(E)}
    cl = []
    def ext(S, cand):
        if len(S) == r + 1: cl.append(S); return
        for v in sorted(cand):
            if v > S[-1]: ext(S + [v], cand & adj[v])
    for v in range(nv): ext([v], adj[v])
    A = lil_matrix((len(cl), len(E)))
    for i, S in enumerate(cl):
        for a, b in itertools.combinations(S, 2): A[i, idx[(a, b)]] = 1
    res = milp(np.ones(len(E)), constraints=LinearConstraint(A.tocsr(), 1, np.inf),
               integrality=np.ones(len(E)), bounds=Bounds(0, 1), options={"time_limit": 600})
    return len(E) - round(res.fun), res.status
for r in (2, 3):
    for n in range(4, 11):
        nv, E = lkn(n); e = len(E)
        q, s = divmod(n - 1, r)
        mc = n * turan(n - 1, r) - (r // 2 if (n % 2 == 1 and s == 0 and q % 2 == 1) else 0)
        exv, st = ex(nv, E, r)
        print(f"r={r} n={n}: e={e} star bound {n*turan(n-1,r)}  ex={exv} (status {st})  maxcut_r={mc}  Turan gap={exv-mc}", flush=True)
