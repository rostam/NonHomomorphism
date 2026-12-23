"""Test: is the circular clique number attained by a circular clique with numerator <= |V(G)|?
For random graphs G on n <= 7 vertices, compare
  A = max{p/q : K_{p/q} -> G, p <= n}   and   B = max{p/q : K_{p/q} -> G, p <= PMAX}.
If B > A ever happens, sup{x : K_x -> G} might not be attained at small numerator."""
import random, sys
from fractions import Fraction as F
from math import gcd

def circ(p, q):
    return [[q <= (j - i) % p <= p - q for j in range(p)] for i in range(p)]

def hom(A, nA, B, nB):
    f = [-1] * nA
    nb = [[j for j in range(nA) if A[i][j]] for i in range(nA)]
    def go(v):
        if v == nA: return True
        for c in range(nB):
            if all(f[u] < 0 or B[c][f[u]] for u in nb[v]):
                f[v] = c
                if go(v + 1): return True
        f[v] = -1
        return False
    return go(0)

def fracs(pmax):
    return sorted({F(p, q) for p in range(2, pmax + 1) for q in range(1, p // 2 + 1) if gcd(p, q) == 1})

def omega_c(G, n, pmax):
    best = F(0)
    for x in fracs(pmax):
        if x <= best: continue
        if hom(circ(x.numerator, x.denominator), x.numerator, G, n): best = x
    return best

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
bad = 0
for trial in range(int(sys.argv[2])):
    n = random.randint(4, int(sys.argv[3])); pe = random.uniform(0.3, 0.8)
    G = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < pe: G[i][j] = G[j][i] = True
    if not any(any(r) for r in G): continue
    A = omega_c(G, n, n); B = omega_c(G, n, 2 * n + 3)
    if B != A:
        bad += 1; print("DIFF", n, A, B, [(i, j) for i in range(n) for j in range(i + 1, n) if G[i][j]])
print("trials done, differences:", bad)
