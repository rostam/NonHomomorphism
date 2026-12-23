"""Computer-checked induction for Conjecture X4: gap(T) <= (n-2)/4 for every tree on n >= 2 vertices.

Rooted tree T (root r). Exact DPs: A0/A1 = max independent set with r out/in;
M0/M1 = max |B| + cut(B) with r out of/in B.  gap(T) = (n-1) + max A - max M.
Child summary: A* = max(A0,A1), c_s = max(M_s, M_{1-s}+1); delta = A*-A0 in {0,1},
eps = c1-c0 in {-1,0,1}; potential P = 4c0 - 4A* - 3n.
For a root with children i (X = sum c0_i, Y = sum A*_i, K = sum n_i, D = sum delta_i, E = sum eps_i,
S = sum P_i = 4X - 4Y - 3K):
   M0 = X, M1 = 1+X+E, A0 = Y, A1 = 1+Y-D, n = 1+K, so
   delta_r = [D=0],  eps_r = 1+max(E,0)-max(0,2+E),
   P_r = S - 3 + 4max(0,2+E) - 4[D=0],
   4(max M - max A) - 3n = S - 3 + 4max(0,1+E) - 4[D=0]        (gap bound needs this >= -2).
CLAIM: P >= LAM[type] for every rooted tree.  Base: single vertex, type (1,-1), P = 1.
Step: P_r is increasing in S, so it suffices to take P_i = LAM[type_i]; then everything is linear
in the child counts k_t on each region (D=0 / D>=1) x (E>=0 / E=-1 / E=-2 / E<=-3);
each region is an integer program, solved exactly below.  Final: same for the gap bound."""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

LAM = {(0, -1): 5, (0, 0): 2, (0, 1): -1, (1, -1): 1, (1, 0): 2, (1, 1): 3}
types = list(LAM); lam = np.array([LAM[t] for t in types], float)
dl = np.array([t[0] for t in types], float); ep = np.array([t[1] for t in types], float)

def region_min(obj, const, cons):
    """min obj.k + const over integer k >= 0, sum k >= 1, plus cons; returns value or None if empty."""
    A = [np.ones(6)]; lo = [1]; hi = [np.inf]
    for a, l, h in cons: A.append(a); lo.append(l); hi.append(h)
    vals = []
    for cap in (60, 120):     # same optimum under both caps => not unbounded below (recession directions have cost >= 0)
        r = milp(obj, constraints=LinearConstraint(np.array(A), lo, hi), integrality=np.ones(6),
                 bounds=Bounds(np.zeros(6), np.full(6, cap)))
        if r.status == 2: return None                # infeasible
        assert r.status == 0, r.message
        vals.append(r.fun)
    assert abs(vals[0] - vals[1]) < 1e-9, ("possibly unbounded", vals)
    return r.fun + const

ok = True
for Dzero in (True, False):
    Dc = (dl, 0, 0) if Dzero else (dl, 1, np.inf)
    for Ename, Ec, m2, m1 in [("E>=0", (ep, 0, np.inf), (2, 1), (1, 1)),     # max(0,2+E)=2+E, max(0,1+E)=1+E
                              ("E=-1", (ep, -1, -1), (2, 1), (0, 0)),
                              ("E=-2", (ep, -2, -2), (0, 0), (0, 0)),
                              ("E<=-3", (ep, -np.inf, -3), (0, 0), (0, 0))]:
        Ev = {"E>=0": 0, "E=-1": -1, "E=-2": -2, "E<=-3": -3}[Ename]
        eps_r = 1 + max(Ev, 0) - max(0, 2 + Ev)          # constant on each region
        lam_r = LAM[(1 if Dzero else 0, eps_r)]
        # P_r - lam_r = sum k*lam - 3 + 4*(m2[0] + m2[1]*E) - 4[D=0] - lam_r
        obj = lam + 4 * m2[1] * ep; const = -3 + 4 * m2[0] - 4 * Dzero - lam_r
        v1 = region_min(obj, const, [Dc, Ec])
        # final gap bound: sum k*lam - 3 + 4*(m1[0] + m1[1]*E) - 4[D=0] + 2 >= 0
        obj2 = lam + 4 * m1[1] * ep; const2 = -3 + 4 * m1[0] - 4 * Dzero + 2
        v2 = region_min(obj2, const2, [Dc, Ec])
        print(f"D{'=0' if Dzero else '>=1'} {Ename:6s} type_r=({int(Dzero)},{eps_r:+d}) "
              f"min(P_r - LAM) = {v1}   min(gap slack) = {v2}")
        ok &= (v1 is None or v1 >= -1e-9) and (v2 is None or v2 >= -1e-9)
print("INDUCTION CLOSES" if ok else "FAILS")
