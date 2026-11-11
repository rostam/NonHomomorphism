import sys, networkx as nx, collections
# leaves of the bridge-block tree = 2-edge-connected pieces incident to exactly one bridge
def leaves(G):
    B = list(nx.bridges(G))
    if not B: return 0
    H = G.copy(); H.remove_edges_from(B)
    comp = {v: i for i, c in enumerate(nx.connected_components(H)) for v in c}
    deg = collections.Counter()
    for a, b in B: deg[comp[a]] += 1; deg[comp[b]] += 1
    return sum(1 for c, d in deg.items() if d == 1)
for f in sys.argv[1:]:
    c = collections.Counter()
    for line in open(f):
        g6, v, _ = line.split()
        c[(leaves(nx.from_graph6_bytes(g6.encode())), int(v))] += 1
    print(f, "(leaf blocks, |L(G),L(P)|): count =", dict(sorted(c.items())))
