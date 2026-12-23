"""Odd-girth analogue of Omega1.  For H with odd girth 2k+1:
   e - ex(G,{C3..C_{2k-1}}) <= |G,H| <= |G,C_{2k+1}|, both ends attained.
Scan: k=2 (interval [e-ex(G,K3), |G,C5|]) and k=3 ([e-ex(G,{C3,C5}), |G,C7|])."""
import sys, itertools
sys.path.insert(0, "../omega_determined")
from turan_scan import g6, maxcut, cliques, min_transversal, homval

def cycles(n, E, L):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    idx = {frozenset(e): k for k, e in enumerate(E)}
    out = set()
    for S in itertools.combinations(range(n), L):
        s0 = S[0]
        for p in itertools.permutations(S[1:]):
            if p[0] > p[-1]: continue
            c = (s0,) + p
            if all(c[(i + 1) % L] in adj[c[i]] for i in range(L)):
                out.add(sum(1 << idx[frozenset((c[i], c[(i + 1) % L]))] for i in range(L)))
    return sorted(out, key=lambda m: bin(m).count("1"))

def Cn(m): return [(i, (i + 1) % m) for i in range(m)]

path = sys.argv[1]; do7 = len(sys.argv) > 2
cnt = dict(tot=0, turan2=0, c5det=0, c5only=0, c7det=0, c7tot=0)
ex_c5only = []
for line in open(path):
    if not line.strip(): continue
    n, E = g6(line); e = len(E)
    if e == 0 or n < 3: continue
    cnt['tot'] += 1
    mc = maxcut(n, E, 2)
    tri = cliques(n, E, 3)
    lo3 = min_transversal(tri, e - mc + 1)          # e - ex(G,K3)
    hi = e - mc
    if lo3 == hi:
        cnt['turan2'] += 1; cnt['c5det'] += 1; c5 = hi
    else:
        c5 = homval(n, E, 5, Cn(5))
        if c5 == lo3:
            cnt['c5det'] += 1; cnt['c5only'] += 1; ex_c5only.append((line.strip(), e, lo3, c5, hi))
    if do7:
        cnt['c7tot'] += 1
        lo35 = min_transversal(cycles(n, E, 5) + tri, hi + 1)
        c7 = hi if lo35 == hi else homval(n, E, 7, Cn(7))
        assert lo35 <= c7 <= c5 + 0 or c7 >= c5
        assert lo35 <= c7 <= hi and c5 <= c7
        if lo35 == c7: cnt['c7det'] += 1
print(path, cnt)
print(" smallest C5-determined but not 2-Turan:", sorted(ex_c5only, key=lambda t: t[1])[:5])
