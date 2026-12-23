"""Child summary of a rooted tree: A0, A* = max(A0,A1); c0 = max(M0, M1+1), c1 = max(M1, M0+1).
type = (d, e) = (A*-A0 in {0,1}, c1-c0 in {-1,0,1});  potential P = 4c0 - 4A* - 3n."""
import sys, networkx as nx
from x4_rooted import rooted
def summary(T, r):
    (a0, a1), (m0, m1) = rooted(T, r); n = T.number_of_nodes()
    A = max(a0, a1); c0 = max(m0, m1 + 1); c1 = max(m1, m0 + 1)
    return (A - a0, c1 - c0), 4 * c0 - 4 * A - 3 * n
if __name__ == "__main__":
    lam = {}
    for n in range(1, int(sys.argv[1]) + 1):
        for T in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            for r in T:
                t, P = summary(T, r)
                if t not in lam or P < lam[t][0]: lam[t] = (P, n, sorted(d for _, d in T.degree()))
    for t in sorted(lam): print(t, lam[t])
