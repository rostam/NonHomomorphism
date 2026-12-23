"""Optimal primal distribution (maps with positive LP mass) and dual weights for rho(K_{x_2i},K_{x_i})."""
import sys, random
import numpy as np
from scipy.optimize import linprog
from sep import circ
from sep3 import rho_circ
import sep3
i = int(sys.argv[1]); j = 2*i; P, Q, R, S = 3*j-1, j, 3*i-1, i
# rerun CG but keep the pool: monkeypatch by copying the loop quickly
_, EG, _ = circ(P, Q)
classes = list(range(Q, P//2+1)); no = len(classes)
dist = lambda u, v: min((v-u) % P, (u-v) % P)
cls = [classes.index(dist(u, v)) for u, v in EG]; N = [cls.count(o) for o in range(no)]
adjM = [[int(min((a-b) % R, (b-a) % R) >= S) for b in range(R)] for a in range(R)]
bvec = lambda f: [sum(1 for k, (u, v) in enumerate(EG) if cls[k] == o and not adjM[f[u]][f[v]]) for o in range(no)]
pool_maps = []
orig_append = list.append
lo, hi, w, maps = rho_circ(P, Q, R, S, log=lambda s: None)
print(f"i={i} rho={hi:.6f}")
print("dual weight per class (total mass):", [round(w[o]*N[o], 4) for o in range(no)])
# primal: distribution over maps minimizing max class break-prob
B = [bvec(f) for f in maps]; m = len(B)
c = np.zeros(m+1); c[-1] = 1
A = [[B[k][o]/N[o] for k in range(m)] + [-1] for o in range(no)]
res = linprog(c, A_ub=A, b_ub=np.zeros(no), A_eq=[[1]*m+[0]], b_eq=[1], bounds=[(0,None)]*m+[(None,None)], method="highs")
print("primal value", round(res.x[-1], 6))
for k in range(m):
    if res.x[k] > 1e-7:
        f = maps[k]
        steps = [ (f[(v+1) % P] - f[v]) % R for v in range(P)]
        steps = [x if x <= R//2 else x - R for x in steps]
        print(f"  mass {res.x[k]:.4f} broken/class {B[k]}  steps f(v+1)-f(v): {''.join('+' if x==1 else '0' if x==0 else '('+str(x)+')' for x in steps)}")
