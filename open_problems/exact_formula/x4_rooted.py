"""Rooted-tree DP data for X4: for rooted T, A_t = max indep set with root in (t=1)/out (t=0),
M_s = max |B|+cut(B) with root in B iff s=1.  gap = n-1+max A - max M.  Look for invariants."""
import sys, itertools, networkx as nx
def rooted(T, r):
    par = {r: None}; order = list(nx.dfs_preorder_nodes(T, r))
    for u in order:
        for w in T[u]:
            if w != par[u]: par[w] = u
    A = {}; M = {}
    for u in reversed(order):
        ch = [w for w in T[u] if w != par[u]]
        A[u] = (sum(max(A[w]) for w in ch), 1 + sum(A[w][0] for w in ch))
        M[u] = tuple(s + sum(max(M[w][s], M[w][1 - s] + 1) for w in ch) for s in (0, 1))
    return A[r], M[r]
if __name__ == "__main__":
 N = int(sys.argv[1]); seen = {}
 for n in range(1, N + 1):
     trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
     for T in trees:
         for r in T:
             (a0, a1), (m0, m1) = rooted(T, r)
             key = (a1 - a0, m1 - m0)
             val = 4 * (max(m0, m1) - max(a0, a1)) - 3 * n          # want >= -2 ... at root level
             seen.setdefault(key, []).append((4*m0 - 4*a0 - 3*n, 4*m0-4*a1-3*n, 4*m1-4*a0-3*n, 4*m1-4*a1-3*n))
 for k in sorted(seen):
     v = seen[k]; print(k, len(v), "min of 4(M_s-A_t)-3n for (s,t)=00,01,10,11:", [min(x[i] for x in v) for i in range(4)])
