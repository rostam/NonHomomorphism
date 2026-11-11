import networkx as nx, itertools
def gadget(kind):
    # a bridgeless cubic graph with one edge subdivided; returns (graph, attach vertex)
    B = nx.complete_graph(4) if kind == 'K4' else nx.petersen_graph()
    B = nx.convert_node_labels_to_integers(B); u, v = next(iter(B.edges)); B.remove_edge(u, v)
    a = max(B) + 1; B.add_edges_from([(u, a), (a, v)]); return B, a
def attach(G, x, kind):
    B, a = gadget(kind); off = max(G) + 1 if len(G) else 0
    G.add_edges_from((p + off, q + off) for p, q in B.edges); G.add_edge(x, a + off)
def tree(internal_edges, n_int, leaves):
    G = nx.Graph(); G.add_nodes_from(range(n_int)); G.add_edges_from(internal_edges)
    it = iter(leaves)
    for x in range(n_int):
        for _ in range(3 - G.degree(x)): attach(G, x, next(it))
    return G
def mid_petersen(kinds):
    G = nx.petersen_graph(); es = [(0,1),(2,3),(5,7),(4,9)][:len(kinds)]
    for (u, v), k in zip(es, kinds):
        s = max(G) + 1; G.remove_edge(u, v); G.add_edges_from([(u, s), (s, v)]); attach(G, s, k)
    return G
cases = {
 'T4 (4xK4)': tree([(0,1)], 2, ['K4']*4),
 'T4 (2xP,2xK4)': tree([(0,1)], 2, ['P','K4','P','K4']),
 'T6 path (6xK4)': tree([(0,1),(1,2),(2,3)], 4, ['K4']*6),
 'T5 (5xK4)': tree([(0,1),(1,2)], 3, ['K4']*5),
 'Petersen mid, 3xK4': mid_petersen(['K4']*3),
 'Petersen mid, 4xK4': mid_petersen(['K4']*4),
 'Petersen mid, P+3xK4': mid_petersen(['P','K4','K4','K4']),
}
with open('data/leafy.g6','w') as f, open('data/leafy.names','w') as g:
    for name, G in cases.items():
        assert all(d == 3 for _, d in G.degree()) and nx.is_connected(G)
        H = nx.convert_node_labels_to_integers(G)
        f.write(nx.to_graph6_bytes(H, header=False).decode()); g.write(name + '\n')
