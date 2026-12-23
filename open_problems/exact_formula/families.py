"""SDP lower bound vs exact |G,H| (MILP) on named families."""
import math, itertools, numpy as np, networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from sdp import sdp, K, C

def exact(n, E, m, EH, time_limit=300):
    adjH = [[] for _ in range(m)]
    for a, b in EH: adjH[a].append(b); adjH[b].append(a)
    nx_ = n * m; ne = len(E); N = nx_ + ne
    rows = []; lo = []; hi = []
    X = lambda v, a: v * m + a
    for v in range(n): rows.append({X(v, a): 1 for a in range(m)}); lo.append(1); hi.append(1)
    for k, (v, w) in enumerate(E):
        for (p, q) in ((v, w), (w, v)):
            for a in range(m):     # k_e + x_{p,a} - sum_{b~a} x_{q,b} <= 1
                r = {nx_ + k: 1, X(p, a): 1}
                for b in adjH[a]: r[X(q, b)] = r.get(X(q, b), 0) - 1
                rows.append(r); lo.append(-np.inf); hi.append(1)
    A = lil_matrix((len(rows), N))
    for i, r in enumerate(rows):
        for j, c in r.items(): A[i, j] = c
    c = np.zeros(N); c[nx_:] = -1
    lb = np.zeros(N); ub = np.ones(N); ub[X(0, 1):X(0, m)] = 0      # vertex 0 -> colour 0 (H vertex-transitive)
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.r_[np.ones(nx_), np.zeros(ne)],
               bounds=Bounds(lb, ub), options={"time_limit": time_limit})
    return ne + round(res.fun), res.status

def kneser(n, k):
    V = list(itertools.combinations(range(n), k)); return nx.Graph([(a, b) for a, b in itertools.combinations(V, 2) if not set(a) & set(b)])
def power_cycle(n, k): return nx.circulant_graph(n, list(range(1, k + 1)))
fams = {
 "Petersen": nx.petersen_graph(), "K(6,2)": kneser(6, 2), "K(7,2)": kneser(7, 2),
 "Mobius-Kantor": nx.LCF_graph(16, [5, -5], 8), "Dodecahedron": nx.dodecahedral_graph(),
 "Grotzsch": nx.mycielski_graph(4), "Chvatal": nx.chvatal_graph(), "Clebsch": None,
 "L(K5)": nx.line_graph(nx.complete_graph(5)), "L(K6)": nx.line_graph(nx.complete_graph(6)),
 "C7^2": power_cycle(7, 2), "C10^2": power_cycle(10, 2), "C11^2": power_cycle(11, 2), "C13^3": power_cycle(13, 3),
 "K4xK4 (tensor)": nx.tensor_product(nx.complete_graph(4), nx.complete_graph(4)),
}
fams["Clebsch"] = nx.Graph([(a, b) for a in range(16) for b in range(16) if bin(a ^ b).count("1") in (1, 4)])
targets = {"K2": (2, K(2)), "K3": (3, K(3)), "C5": (5, C(5)), "C7": (7, C(7))}
print("| G | n | e | " + " | ".join(f"{t}: SDP lb / exact" for t in targets) + " |")
for name, G in fams.items():
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes(); E = list(G.edges())
    cells = []
    for t, (m, EH) in targets.items():
        s = sdp(n, E, m, EH); l = math.ceil(len(E) - s - 1e-4)
        ex, st = exact(n, E, m, EH)
        cells.append(f"{len(E)-s:.3f}→{l} / {ex}{'' if st == 0 else '?'}{' ✓' if l == ex else ''}")
    print(f"| {name} | {n} | {len(E)} | " + " | ".join(cells) + " |", flush=True)
