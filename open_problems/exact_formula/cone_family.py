import networkx as nx
from cone_gap import gap
def cherry_star(m):
    T = nx.Graph(); c = 0; k = 1
    for _ in range(m + 1): T.add_edge(c, k); k += 1
    for _ in range(m):
        x = k; T.add_edge(c, x); T.add_edge(x, k + 1); T.add_edge(x, k + 2); k += 3
    return T
for m in range(1, 12):
    T = cherry_star(m); print(m, T.number_of_nodes(), gap(T))
