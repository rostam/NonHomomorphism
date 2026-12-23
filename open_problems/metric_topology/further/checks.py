"""Sanity checks for the 'further' results.
1. Cayley form: K_{(3k-1)/k} = Cay(Z_{3k-1}, {x : x = 1 mod 3}) via index m -> vertex k m.
2. Product inequality s(GxG', HxH') >= s(G,H) s(G',H') on small cases (exact rho via sep.py)."""
import sys; sys.path.insert(0, '.')
from itertools import combinations
from fractions import Fraction as F
from sep import rho, circ, complete

for k in range(1, 30):
    N = 3 * k - 1
    A = {frozenset(e) for e in combinations(range(N), 2) if k <= (e[1] - e[0]) <= N - k}
    B = {frozenset(((k * u) % N, (k * v) % N)) for u, v in combinations(range(N), 2) if ((v - u) % N) % 3 == 1 or ((u - v) % N) % 3 == 1}
    assert A == B, k
print("Cayley form verified for k < 30")

def tensor(G, H):
    nG, EG, _ = G; nH, EH, _ = H
    E = []
    for (a, b) in EG:
        for (c, d) in EH:
            E.append((a * nH + c, b * nH + d)); E.append((a * nH + d, b * nH + c))
    E = [tuple(sorted(e)) for e in E]
    return nG * nH, sorted(set(E)), []

def core_of_K2xK3():
    return circ(6, 3)  # K2 x K3 = C6, hom-equivalent to K2

cases = [("C5", circ(5, 2), "K2", complete(2), "K4", complete(4), "K3", complete(3)),
         ("K4", complete(4), "C5", circ(5, 2), "C7", circ(7, 3), "K2", complete(2)),
         ("K5", complete(5), "K3", complete(3), "C5", circ(5, 2), "K2", complete(2))]
for nG, G, nH, H, nG2, G2, nH2, H2 in cases:
    r1 = rho(G, H)[0]; r2 = rho(G2, H2)[0]
    P = tensor(G, G2); T = tensor(H, H2)
    rp = rho(P, T, vt=False)[0]
    print(f"s({nG}x{nG2}, {nH}x{nH2}) = {1-rp}  >=  s({nG},{nH}) s({nG2},{nH2}) = {(1-r1)*(1-r2)}  ok={1-rp >= (1-r1)*(1-r2)}", flush=True)
