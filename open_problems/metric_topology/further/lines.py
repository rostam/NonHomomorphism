"""L_n: vertices 0..n-1, x<y adjacent iff y-x = 1 (mod 3).  L_{3k-1} = K_{(3k-1)/k}.
Which circular clique is L_n hom-equivalent to?  (chi_c via homs into K_{p/q}, p <= 3n)."""
import sys; sys.path.insert(0, '.')
def circ(p, q):
    return [[q <= (j - i) % p <= p - q for j in range(p)] for i in range(p)]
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
from fractions import Fraction as F
from math import gcd
def L(n): return [[x != y and ((max(x,y)-min(x,y)) % 3 == 1) for y in range(n)] for x in range(n)]
for n in range(2, 15):
    A = L(n)
    fr = sorted({F(p, q) for p in range(2, 3 * n) for q in range(1, p // 2 + 1) if gcd(p, q) == 1 and F(p,q) <= 3})
    chi = next(x for x in fr if hom(A, n, circ(x.numerator, x.denominator), x.numerator))
    back = hom(circ(chi.numerator, chi.denominator), chi.numerator, A, n)
    print(n, "chi_c =", chi, " K_chi -> L_n:", back)
