import sys, networkx as nx, collections
for f in sys.argv[1:]:
    d = collections.Counter(); worst = {}
    for line in open(f):
        g6, v, e = line.split(); v = int(v); e = int(e)
        gr = nx.girth(nx.from_graph6_bytes(g6.encode()))
        d[(gr, v)] += 1
        if v > worst.get(gr, (-1,))[0]: worst[gr] = (v, g6)
    print(f, dict(sorted(d.items())), "max per girth:", {k: w[0] for k, w in worst.items()})
