"""Turan gap of cones K1 v T over trees T, r = 2.
 ex(K1vT,K3) = e(T) + alpha(T);  mc2(K1vT) = max_B (|B| + cut_T(B))  (apex on the other side).
 gap(T) = e(T) + alpha(T) - max_B(|B| + cut(B)).  Both by tree DP."""
import sys, networkx as nx

def dp(T, root=0):
    order = list(nx.dfs_preorder_nodes(T, root)); par = {root: None}
    for u in order:
        for w in T[u]:
            if w != par[u]: par[w] = u
    A = {}; M = {}
    for u in reversed(order):
        ch = [w for w in T[u] if w != par[u]]
        A[u] = (sum(max(A[w]) for w in ch), 1 + sum(A[w][0] for w in ch))         # (u out, u in)
        # M[u][s]: best |B|+cut in subtree, u in B iff s==1
        M[u] = tuple((s) + sum(max(M[w][s] , M[w][1 - s] + 1) for w in ch) for s in (0, 1))
    return max(A[root]), max(M[root])

def gap(T):
    a, m = dp(T); return T.number_of_edges() + a - m

if __name__ == "__main__":
  N = int(sys.argv[1])
  for n in range(2, N + 1):
      best = max(((gap(T), T) for T in nx.nonisomorphic_trees(n)), key=lambda t: t[0])
      print(n, "max gap", best[0], "e.g. degree seq", sorted((d for _, d in best[1].degree()), reverse=True), flush=True)
