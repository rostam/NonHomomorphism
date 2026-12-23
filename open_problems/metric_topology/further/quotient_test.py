"""Lemma test for attainment of omega_c.
For K_{p/q} (lowest terms) and 1 <= t <= q-1, let Q_t = K_{p/q} with vertices 0 and t identified
(they are non-adjacent, so Q_t is loopless).  Check that the right Farey parent p''/q'' of p/q
(the fraction > p/q with smaller numerator closest to it) satisfies K_{p''/q''} -> Q_t.
If this holds, every non-injective hom K_{p/q} -> G factors through some Q_t, so
K_{p''/q''} -> G, and the circular clique number is attained with numerator <= |V(G)|."""
import sys
from math import gcd
from fractions import Fraction as F

def circ(p, q):
    return [[q <= (j - i) % p <= p - q for j in range(p)] for i in range(p)]

def quotient(p, q, t):
    A = circ(p, q)
    keep = [v for v in range(p) if v != t]  # t merged into 0
    idx = {v: k for k, v in enumerate(keep)}
    m = len(keep)
    B = [[False] * m for _ in range(m)]
    for u in range(p):
        for v in range(p):
            if A[u][v]:
                a = idx[0 if u == t else u]; b = idx[0 if v == t else v]
                assert a != b
                B[a][b] = True
    return B, m

def hom(A, nA, B, nB):
    f = [-1] * nA
    nb = [[j for j in range(i) if A[i][j]] for i in range(nA)]
    def go(v):
        if v == nA: return True
        for c in range(nB):
            if all(B[c][f[u]] for u in nb[v]):
                f[v] = c
                if go(v + 1): return True
        f[v] = -1
        return False
    return go(0)

def right_parent(p, q):
    best = None
    for a in range(2, p):
        for b in range(1, a // 2 + 1):
            if gcd(a, b) == 1 and F(a, b) > F(p, q) and (best is None or F(a, b) < best):
                best = F(a, b)
    return best

PMAX = int(sys.argv[1])
fails = 0
for p in range(5, PMAX + 1):
    for q in range(2, p // 2 + 1):
        if gcd(p, q) != 1: continue
        rp = right_parent(p, q)
        if rp is None: continue
        for t in range(1, q):
            B, m = quotient(p, q, t)
            ok = hom(circ(rp.numerator, rp.denominator), rp.numerator, B, m)
            if not ok:
                fails += 1; print("FAIL", p, q, t, rp)
    print("p =", p, "done, fails so far", fails, flush=True)
