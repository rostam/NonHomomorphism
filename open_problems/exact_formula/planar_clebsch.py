"""Sanity check of the restricted duality used in direction 2:
every triangle-free planar graph maps to the Clebsch graph (Naserasr 2007).
Also lists triangle-free graphs (planar or not) with no homomorphism to C5."""
import sys, itertools, networkx as nx
sys.path.insert(0, "../omega_determined")
from turan_scan import g6

def hom(n, E, m, adjH):
    nb = [[] for _ in range(n)]
    for a, b in E: nb[max(a, b)].append(min(a, b))
    f = [-1] * n
    def go(v):
        if v == n: return True
        for c in range(m):
            if all(adjH[c][f[u]] for u in nb[v]):
                f[v] = c
                if go(v + 1): return True
        return False
    return go(0)

cl = [[bin(a ^ b).count("1") in (1, 4) for b in range(16)] for a in range(16)]
c5 = [[(a - b) % 5 in (1, 4) for b in range(5)] for a in range(5)]
for n in range(3, 9):
    tf = pl = bad_cl = 0; noC5 = []; noC5pl = []
    for line in open(f"../../SourceCode/n{n}.g6"):
        if not line.strip(): continue
        n_, E = g6(line); G = nx.Graph(E)
        if any(True for _ in (c for c in nx.enumerate_all_cliques(G) if len(c) == 3)): continue
        tf += 1
        planar = nx.check_planarity(G)[0]
        if planar:
            pl += 1
            if not hom(n_, E, 16, cl): bad_cl += 1
        if not hom(n_, E, 5, c5):
            noC5.append(line.strip())
            if planar: noC5pl.append(line.strip())
    print(f"n={n}: triangle-free {tf}, planar {pl}, planar not->Clebsch {bad_cl}, not->C5 {len(noC5)} {noC5[:4]}, planar not->C5 {noC5pl[:4]}", flush=True)
