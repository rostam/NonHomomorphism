# Independent check: does G -> C5? Plain backtracking with forward checking (domains), no shared code.
import networkx as nx, itertools, sys
sys.setrecursionlimit(10000)
def maps_to_C5(G):
    G = nx.convert_node_labels_to_integers(G)
    adj = {i: set(G[i]) for i in G}
    ok = lambda a, b: (a - b) % 5 in (1, 4)
    dom = {v: set(range(5)) for v in G}; dom[0] = {0}      # C5 vertex-transitive
    def bt(dom):
        free = [v for v in dom if len(dom[v]) > 1]
        if not free: return all(ok(next(iter(dom[u])), next(iter(dom[v]))) for u, v in G.edges)
        v = min(free, key=lambda x: len(dom[x]))
        for c in sorted(dom[v]):
            nd = {u: set(d) for u, d in dom.items()}; nd[v] = {c}; stack = [v]; dead = False
            while stack and not dead:
                x = stack.pop()
                for y in adj[x]:
                    new = {b for b in nd[y] if any(ok(a, b) for a in nd[x])}
                    if new != nd[y]:
                        nd[y] = new
                        if not new: dead = True; break
                        stack.append(y)
            if not dead and bt(nd): return True
        return False
    return bt(dom)
def min_delete_upto(G, k):
    # smallest j<=k such that deleting some j edges gives a C5-colourable graph
    E = list(G.edges)
    for j in range(k + 1):
        for S in itertools.combinations(E, j):
            H = G.copy(); H.remove_edges_from(S)
            if maps_to_C5(H): return j, S
    return None
fano = [{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]
V = [frozenset(s) for s in itertools.combinations(range(7), 3) if set(s) not in fano]
cox = nx.Graph([(a, b) for a, b in itertools.combinations(V, 2) if not a & b])
mcg = nx.LCF_graph(24, [12, 7, -7], 8)
for name, G in [('Petersen', nx.petersen_graph()), ('McGee', mcg), ('Coxeter', cox)]:
    print(name, 'girth', nx.girth(G), 'n', G.number_of_nodes(), '-> |G,C5| =', min_delete_upto(G, 2)[0])
