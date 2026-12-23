"""Round 2: test Theorem A (distance to up/down continents) and Theorem B (lattice squares are l_inf
rectangles for the log metric D), log-metric embedding, geography data for the HTML map."""
import json, os, sys, math, itertools, random
import numpy as np
import networkx as nx
sys.path.insert(0, "/home/rostam/kara/NonHomomorphism/open_problems/metric_topology")
import sep2

HERE = os.path.dirname(os.path.abspath(__file__))
L = json.load(open(f"{HERE}/landmarks.json"))
W = json.load(open(f"{HERE}/world_data.json"))
out = {}

def tonx(G):
    g = nx.Graph(); g.add_nodes_from(range(G[0])); g.add_edges_from(map(tuple, G[1])); return g
def fromnx(g):
    g = nx.convert_node_labels_to_integers(g); return (g.number_of_nodes(), [tuple(sorted(e)) for e in g.edges()])
def auts(G, cap=3000):
    g = tonx(G); gens = []
    for k, m in enumerate(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter()):
        gens.append([m[i] for i in range(G[0])])
        if k > cap: break
    return gens, len({p[0] for p in gens}) == G[0]
def rho(G, H):
    if not G[1]: return 0.0, 0.0
    gG, _ = auts(G); _, vt = auts(H)
    lo, hi, _ = sep2.rho_bounds((G[0], G[1], gG), (H[0], H[1], None), vt=vt, restarts=30, tlim=60, maxit=300)
    return max(0.0, lo), max(0.0, hi)
def union(G, H): return fromnx(nx.disjoint_union(tonx(G), tonx(H)))
def prod(G, H): return fromnx(nx.tensor_product(tonx(G), tonx(H)))

random.seed(1)
squares = [("K3", "Grotzsch"), ("K7/2", "W5"), ("R2:FUxuo", "R4:FQzuo")]
res = []
for a, b in squares:
    G, H = L[a], L[b]
    V = {"G": G, "H": H, "GxH": prod(G, H), "G+H": union(G, H)}
    r = {}
    for x, y in itertools.permutations(V, 2):
        r[(x, y)] = rho(V[x], V[y])
        print(a, b, x, "->", y, r[(x, y)], flush=True)
    mid = {k: (v[0] + v[1]) / 2 for k, v in r.items()}
    q = {k: -math.log(1 - v) for k, v in mid.items()}
    D = lambda x, y: max(q[(x, y)], q[(y, x)])
    d = lambda x, y: 1 - (1 - mid[(x, y)]) * (1 - mid[(y, x)])
    rec = dict(G=a, H=b, n_prod=V["GxH"][0],
               rho_GH=r[("G", "H")], rho_HG=r[("H", "G")],
               # Theorem A
               d_G_union=d("G", "G+H"), predicted_rho_HG=mid[("H", "G")],
               d_G_prod=d("G", "GxH"), predicted_rho_GH=mid[("G", "H")],
               # Theorem B: sides and diagonals of the square
               D_sides=dict(G_union=D("G", "G+H"), G_prod=D("G", "GxH"), H_union=D("H", "G+H"), H_prod=D("H", "GxH")),
               D_diag_GH=D("G", "H"), D_diag_union_prod=D("G+H", "GxH"),
               linf_prediction=max(D("G", "G+H"), D("G", "GxH")),
               bound_gaps=max(v[1] - v[0] for v in r.values()))
    res.append(rec)
out["squares"] = res

# ---- matrix-level Theorem A on the landmark matrix ----
names = W["full"][:-1]; N = len(names)
R = {}
for line in open(f"{HERE}/rho.jsonl"):
    x = json.loads(line); k = (x["G"], x["H"])
    if k in R: x["lo"] = max(x["lo"], R[k]["lo"]); x["hi"] = min(x["hi"], R[k]["hi"])
    R[k] = x
rho_lo = np.array([[0 if i == j else max(0, R[(names[i], names[j])]["lo"]) for j in range(N)] for i in range(N)])
rho_hi = np.array([[0 if i == j else max(0, R[(names[i], names[j])]["hi"]) for j in range(N)] for i in range(N)])
Dm = np.array(W["D"])[:N, :N]
hom = rho_hi < 1e-7
up_viol = dn_viol = up_att = dn_att = tot = 0
for g in range(N):
    for t in range(N):
        if g == t: continue
        tot += 1
        upT = [h for h in range(N) if hom[t, h]]; dnT = [h for h in range(N) if hom[h, t]]
        mu = min(Dm[g, h] for h in upT); md = min(Dm[g, h] for h in dnT)
        # rigorous: d(G,H) for H in upT is >= rho(T,G); compare with lower bound
        if mu < rho_lo[t, g] - 1e-6: up_viol += 1
        if md < rho_lo[g, t] - 1e-6: dn_viol += 1
        if abs(mu - (rho_lo[t, g] + rho_hi[t, g]) / 2) < 1e-6: up_att += 1
        if abs(md - (rho_lo[g, t] + rho_hi[g, t]) / 2) < 1e-6: dn_att += 1
out["thmA_matrix"] = dict(pairs=tot, up_violations=up_viol, down_violations=dn_viol,
                          up_attained_by_a_landmark=up_att, down_attained_by_a_landmark=dn_att)

# ---- log metric D = max(q(G,H), q(H,G)), q = -log s ----
rho_m = np.array(W["rho"])[:N, :N]
s = 1 - rho_m; q = -np.log(s); DL = np.maximum(q, q.T)
om = np.array(W["omega"][:N], float)
DLI = np.zeros((N + 1, N + 1)); DLI[:N, :N] = DL
DLI[:N, N] = DLI[N, :N] = -np.log(1 - 1 / om)          # q(K_inf, G) = -log(1 - 1/omega), q(G, K_inf) = 0
np.fill_diagonal(DLI, 0)
from sklearn.manifold import MDS
def stress(M, X):
    d = np.linalg.norm(X[:, None] - X[None], axis=2); iu = np.triu_indices(len(M), 1)
    return float(np.sqrt(((M[iu] - d[iu]) ** 2).sum() / (M[iu] ** 2).sum()))
def deltas(M):
    o = []
    for a, b, c, e in itertools.combinations(range(len(M)), 4):
        S = sorted([M[a, b] + M[c, e], M[a, c] + M[b, e], M[a, e] + M[b, c]]); o.append((S[2] - S[1]) / 2)
    return np.array(o)
logst = {}; XL = {}
for k in (2, 3, 5):
    XL[k] = MDS(n_components=k, dissimilarity="precomputed", n_init=8, random_state=0, normalized_stress="auto").fit_transform(DLI)
    logst[k] = stress(DLI, XL[k])
dl = deltas(DLI)
out["log_metric"] = dict(diam=float(DLI.max()), stress_smacof=logst, gromov_delta=float(dl.max()),
                         delta_over_diam=float(dl.max() / DLI.max()),
                         triangle_violations=int(sum(DLI[i, k] > DLI[i, j] + DLI[j, k] + 1e-9
                                                     for i, j, k in itertools.permutations(range(N + 1), 3))),
                         corr_axis_vs_latitude=[float(abs(np.corrcoef(XL[2][:, c], np.append(1 / om, 0))[0, 1])) for c in range(2)])
W["mdslog2"] = np.round(XL[2], 5).tolist(); W["DL"] = np.round(DLI, 6).tolist()

# ---- geography: odd girth, latitude ----
def odd_girth(G):
    g = tonx(G); best = math.inf
    for v in g:
        lev = nx.single_source_shortest_path_length(g, v)
        for a, b in g.edges():
            if lev.get(a) is not None and lev[a] == lev[b]: best = min(best, 2 * lev[a] + 1)
    return best
og = [odd_girth(L[n]) for n in names]
W["oddgirth"] = [None if g == math.inf else g for g in og] + [3]
W["latitude"] = [1 / o for o in om] + [0]
W["round2"] = out
json.dump(W, open(f"{HERE}/world_data.json", "w"))
json.dump(out, open(f"{HERE}/round2_summary.json", "w"), indent=1, default=str)

import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
fig, axs = plt.subplots(1, 2, figsize=(18, 8.5))
lbl = W["names"]
for ax, X, t in ((axs[0], np.array(W["mds2"]), "ratio metric d"), (axs[1], XL[2], "log metric D = max(q(G,H),q(H,G))")):
    sc = ax.scatter(X[:, 0], X[:, 1], c=W["latitude"], cmap="viridis", s=45)
    for i in range(N + 1): ax.annotate(lbl[i], X[i], fontsize=6.5, xytext=(3, 3), textcoords="offset points")
    sp = sorted([i for i in range(N) if W["chic"][i] is not None], key=lambda i: W["chic"][i])
    ax.plot(X[sp, 0], X[sp, 1], "-", color="#d62728", lw=1, alpha=0.7, label="circular-line spine")
    ax.set_title(t); ax.set_aspect("equal"); ax.legend(fontsize=8)
fig.colorbar(sc, ax=axs, shrink=0.7, label="latitude 1/omega")
fig.savefig(f"{HERE}/mds2_log_vs_ratio.png", dpi=140); plt.close(fig)
print(json.dumps(out, indent=1, default=str))
