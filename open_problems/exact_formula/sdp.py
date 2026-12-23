"""Basic SDP (vector homomorphism) lower bound for |G,H|.
Vectors x_{v,a} (v in V(G), a in V(H)) and x_0 with  sum_a x_{v,a} = x_0, |x_0| = 1,
<x_{v,a}, x_{v,b}> = 0 (a != b),  <x_{v,a}, x_{w,b}> >= 0.
kept(vw) = sum_{ab in E(H) both orientations} <x_{v,a}, x_{w,b}>,  SDP = max sum kept >= e - |G,H|.
So |G,H| >= ceil(e - SDP)."""
import sys, math, itertools, numpy as np, cvxpy as cp
sys.path.insert(0, "../omega_determined")
from turan_scan import g6, homval

def sdp(n, E, m, EH, solver="CLARABEL"):
    N = n * m + 1; X = cp.Variable((N, N), PSD=True)
    I = lambda v, a: 1 + v * m + a
    cons = [X[0, 0] == 1]
    for v in range(n):
        cons.append(sum(X[I(v, a), 0] for a in range(m)) == 1)
        for a in range(m):
            cons.append(X[I(v, a), I(v, a)] == X[I(v, a), 0])          # x_{v,a}^2 = <x_{v,a},x_0>
            for b in range(a + 1, m): cons.append(X[I(v, a), I(v, b)] == 0)
    cons.append(X >= 0)
    H = set(EH) | {(b, a) for a, b in EH}
    obj = sum(X[I(v, a), I(w, b)] for v, w in E for a, b in H)
    p = cp.Problem(cp.Maximize(obj), cons); p.solve(solver=solver)
    return p.value

def lb(n, E, m, EH): return math.ceil(len(E) - sdp(n, E, m, EH) - 1e-4)

K = lambda m: [(a, b) for a in range(m) for b in range(a + 1, m)]
C = lambda m: [(i, (i + 1) % m) for i in range(m)]
if __name__ == "__main__":
    targets = {"K2": (2, K(2)), "K3": (3, K(3)), "C5": (5, C(5))}
    for n in map(int, sys.argv[1:]):
        stat = {t: [0, 0] for t in targets}; gaps = {t: {} for t in targets}
        for line in open(f"../../SourceCode/n{n}.g6"):
            if not line.strip(): continue
            n_, E = g6(line)
            if not E: continue
            for t, (m, EH) in targets.items():
                ex = homval(n_, E, m, EH); l = lb(n_, E, m, EH)
                assert l <= ex, (line, t, l, ex)
                stat[t][l == ex] += 1; gaps[t][ex - l] = gaps[t].get(ex - l, 0) + 1
        print(f"n={n}", {t: f"SDP exact {a[1]}/{a[0]+a[1]} gaps {gaps[t]}" for t, a in stat.items()}, flush=True)
