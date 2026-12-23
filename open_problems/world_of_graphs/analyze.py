"""Analyse the landmark distance matrix: MDS/Isomap, stress, four-point hyperbolicity, NJ tree fit,
clusters, landmark chains. Writes PNGs, summary.json, world_data.json."""
import json, os, itertools, math
import numpy as np
import networkx as nx
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.cluster.hierarchy import linkage, fcluster, cophenet, dendrogram
from scipy.spatial.distance import squareform
from sklearn.manifold import MDS, Isomap

HERE = os.path.dirname(os.path.abspath(__file__))
L = json.load(open(f"{HERE}/landmarks.json"))
R = {}
for line in open(f"{HERE}/rho.jsonl"):
    r = json.loads(line); k = (r["G"], r["H"])
    if k in R:
        r["lo"] = max(r["lo"], R[k]["lo"]); r["hi"] = min(r["hi"], R[k]["hi"]); r["exact"] = r["hi"] - r["lo"] < 1e-6
    R[k] = r

names = [n for n in L if n != "Mobius8"]   # Mobius8 = C8(1,4) is isomorphic to K8/3 (d = 0); dropped
if os.environ.get("SUBSET"):
    import itertools as _it
    keep = []
    for n in names:
        if all((n, m) in R and (m, n) in R for m in keep): keep.append(n)
    names = keep
    if not all(f"K{k}" in names for k in range(2, 7)): raise SystemExit("subset lacks K_n")
short = {n: (n.split(":")[0] if n.startswith("R") and ":" in n else n) for n in names}
short["Mobius12"] = "Mobius12=K12/5"
N = len(names)
lo = np.zeros((N, N)); hi = np.zeros((N, N)); missing = []
for i, a in enumerate(names):
    for j, b in enumerate(names):
        if i == j: continue
        if (a, b) in R: lo[i, j] = R[(a, b)]["lo"]; hi[i, j] = R[(a, b)]["hi"]
        else: missing.append((a, b)); lo[i, j] = np.nan; hi[i, j] = np.nan
lo = np.clip(lo, 0, 1); hi = np.clip(hi, 0, 1)
gap0 = int(((hi - lo) > 1e-6).sum())
# rigorous bound propagation via s(A,C) >= s(A,B) s(B,C)  (s = 1 - rho)
for _ in range(6):
    sl, sh = 1 - hi, 1 - lo                       # bounds on s
    np.fill_diagonal(sl, 1); np.fill_diagonal(sh, 1)
    # s(G,H) >= s(G,K) s(K,H)
    new_sl = np.max(sl[:, :, None] * sl[None, :, :], axis=1)
    # s(G,H) <= s(G,K)/s(H,K)   and   s(G,H) <= s(K,H)/s(K,G)
    with np.errstate(divide="ignore", invalid="ignore"):
        U = np.full((N, N), 1.0)
        for k in range(N):
            a = sh[:, k][:, None] / np.where(sl[:, k][None, :] > 0, sl[:, k][None, :], np.nan)   # s(G,K)/s(H,K)
            b = sh[k, :][None, :] / np.where(sl[k, :][:, None] > 0, sl[k, :][:, None], np.nan)   # s(K,H)/s(K,G)
            U = np.fmin(U, np.fmin(a, b))
    sl = np.maximum(sl, new_sl); sh = np.minimum(sh, U)
    np.fill_diagonal(sl, 1); np.fill_diagonal(sh, 1)
    hi2, lo2 = 1 - sl, 1 - sh
    np.fill_diagonal(hi2, 0); np.fill_diagonal(lo2, 0)
    assert (lo2 <= hi2 + 1e-7).all()
    lo, hi = np.maximum(lo, lo2), np.minimum(hi, hi2)
gap1 = int(((hi - lo) > 1e-6).sum())
json.dump(sorted([[names[i], names[j], float(hi[i, j] - lo[i, j])] for i in range(N) for j in range(N) if hi[i, j] - lo[i, j] > 1e-6],
                 key=lambda x: -x[2]), open(f"{HERE}/gaps.json", "w"))
rho = (lo + hi) / 2
s = 1 - rho
D = 1 - s * s.T
Dlo = 1 - (1 - lo) * (1 - lo.T); Dhi = 1 - (1 - hi) * (1 - hi.T)
np.fill_diagonal(D, 0); np.fill_diagonal(Dlo, 0); np.fill_diagonal(Dhi, 0)
hom = hi < 1e-7                                   # G -> H  iff rho(G,H) = 0
np.fill_diagonal(hom, True)
nexact = sum(1 for k in R.values() if k["exact"]); ntot = len(R)

# graph invariants
def nxg(n):
    G = nx.Graph(); G.add_nodes_from(range(L[n][0])); G.add_edges_from(map(tuple, L[n][1])); return G
omega = {n: max(len(c) for c in nx.find_cliques(nxg(n))) for n in names}
kidx = {k: names.index(f"K{k}") for k in range(2, 7)}
chi = {}
for i, n in enumerate(names):
    chi[n] = next((k for k in range(2, 7) if hom[i, kidx[k]]), 7)
def family(n):
    if n.startswith("K") and "/" not in n and n[1:].isdigit(): return "complete"
    if n.startswith("C") and n[1:].isdigit(): return "odd cycle"
    if n.startswith("K") and "/" in n: return "circular clique"
    if n.startswith("R"): return "random core (n<=8)"
    if n.startswith(("Mobius",)): return "Moebius ladder"
    if n.startswith(("W",)): return "wheel"
    if n.startswith(("Grotzsch", "Mycielski")): return "Mycielski"
    return "named (Kneser/Petersen/Clebsch/Chvatal)"
fam = {n: family(n) for n in names}
def chic(n):
    if fam[n] == "complete": return float(n[1:])
    if fam[n] == "odd cycle": k = int(n[1:]); return k / ((k - 1) / 2)
    if fam[n] == "circular clique": p, q = n[1:].split("/"); return int(p) / int(q)
    if n == "Mobius12": return 12 / 5
    return None

# add K_infinity as ideal point
namesI = names + ["K_inf"]
DI = np.zeros((N + 1, N + 1)); DI[:N, :N] = D
for i, n in enumerate(names): DI[i, N] = DI[N, i] = 1.0 / omega[n]

summary = dict(n_landmarks=N, ordered_pairs=N * (N - 1), solver_rows=ntot, exact_pairs_solver=nexact, gaps_before_propagation=gap0,
               gaps_after_propagation=gap1, exact_pairs=N * (N - 1) - gap1, missing=len(missing),
               max_bound_gap=float(np.nanmax(Dhi - Dlo)))

# zero-distance pairs (hom-equivalent) and triangle inequality
summary["zero_pairs"] = [(names[i], names[j]) for i, j in itertools.combinations(range(N), 2) if D[i, j] < 1e-9]
viol = 0; worst = 0
for i, j, k in itertools.permutations(range(N + 1), 3):
    e = DI[i, k] - DI[i, j] - DI[j, k]
    if e > 1e-7: viol += 1; worst = max(worst, e)
summary["triangle_violations"] = viol; summary["triangle_worst"] = worst

# ---------- classical MDS ----------
def cmds(M, k):
    n = len(M); J = np.eye(n) - 1 / n
    B = -0.5 * J @ (M ** 2) @ J
    ev, V = np.linalg.eigh(B); idx = ev.argsort()[::-1]; ev, V = ev[idx], V[:, idx]
    X = V[:, :k] * np.sqrt(np.maximum(ev[:k], 0))
    return X, ev
def stress(M, X):
    d = np.linalg.norm(X[:, None] - X[None], axis=2)
    iu = np.triu_indices(len(M), 1)
    return float(np.sqrt(((M[iu] - d[iu]) ** 2).sum() / (M[iu] ** 2).sum()))
X2, ev = cmds(DI, 2); X3, _ = cmds(DI, 3)
pos = ev[ev > 1e-12]; neg = ev[ev < -1e-12]
summary["cmds_eigs_top10"] = [float(x) for x in ev[:10]]
summary["cmds_neg_mass"] = float(-neg.sum() / np.abs(ev).sum())
summary["cmds_frac_top"] = {k: float(ev[:k].sum() / pos.sum()) for k in (1, 2, 3, 5, 10)}
smacof = {}
Xs = {}
for k in (1, 2, 3, 4, 5, 8):
    m = MDS(n_components=k, dissimilarity="precomputed", n_init=8, random_state=0, normalized_stress="auto", metric=True)
    Xk = m.fit_transform(DI); Xs[k] = Xk; smacof[k] = stress(DI, Xk)
summary["stress_cmds"] = {2: stress(DI, X2), 3: stress(DI, X3)}
summary["stress_smacof"] = smacof
iso = Isomap(n_neighbors=6, n_components=2, metric="precomputed")
XI = iso.fit_transform(DI)
_d = np.linalg.norm(XI[:, None] - XI[None], axis=2); _iu = np.triu_indices(len(DI), 1)
XI = XI * (DI[_iu] @ _d[_iu]) / (_d[_iu] @ _d[_iu])          # optimal global scaling
summary["stress_isomap2_raw"] = stress(DI, XI)

# ---------- four-point condition / Gromov delta ----------
def deltas(M):
    n = len(M); out = []
    for a, b, c, d in itertools.combinations(range(n), 4):
        S = sorted([M[a, b] + M[c, d], M[a, c] + M[b, d], M[a, d] + M[b, c]])
        out.append(((S[2] - S[1]) / 2, S[2]))
    return np.array(out)
dl = deltas(DI)
diam = DI.max()
summary["gromov_delta_max"] = float(dl[:, 0].max())
summary["diam"] = float(diam)
summary["delta_over_diam"] = float(dl[:, 0].max() / diam)
summary["delta_mean"] = float(dl[:, 0].mean())
summary["delta_rel_mean"] = float((2 * dl[:, 0] / dl[:, 1]).mean())   # scale-free per quadruple
# baselines: random points in R^2 and R^5 scaled to same diameter, and a random tree metric
rng = np.random.default_rng(0)
def base(dim):
    P = rng.random((N + 1, dim)); M = np.linalg.norm(P[:, None] - P[None], axis=2); M *= diam / M.max()
    b = deltas(M); return float(b[:, 0].max() / diam), float((2 * b[:, 0] / b[:, 1]).mean())
summary["baseline_euclid2"] = base(2); summary["baseline_euclid5"] = base(5)
# ultrametric check on the same quadruple spirit: 3-point
ultra = []
for a, b, c in itertools.combinations(range(N + 1), 3):
    S = sorted([DI[a, b], DI[a, c], DI[b, c]]); ultra.append((S[2] - S[1]) / S[2] if S[2] > 0 else 0)
summary["ultrametric_violation_mean"] = float(np.mean(ultra))

# ---------- neighbour-joining tree fit ----------
def nj(M, labels):
    M = M.copy(); nodes = list(range(len(M))); T = nx.Graph(); nxt = len(M)
    act = list(range(len(M))); Dm = {(i, j): M[i, j] for i in act for j in act}
    while len(act) > 2:
        n = len(act); r = {i: sum(Dm[i, j] for j in act if j != i) for i in act}
        best = None
        for i, j in itertools.combinations(act, 2):
            q = (n - 2) * Dm[i, j] - r[i] - r[j]
            if best is None or q < best[0]: best = (q, i, j)
        _, i, j = best; u = nxt; nxt += 1
        li = max(0, 0.5 * Dm[i, j] + (r[i] - r[j]) / (2 * (n - 2))); lj = max(0, Dm[i, j] - li)
        T.add_edge(i, u, weight=li); T.add_edge(j, u, weight=lj)
        for k in act:
            if k not in (i, j): Dm[u, k] = Dm[k, u] = 0.5 * (Dm[i, k] + Dm[j, k] - Dm[i, j])
        Dm[u, u] = 0; act = [k for k in act if k not in (i, j)] + [u]
    i, j = act; T.add_edge(i, j, weight=max(0, Dm[i, j]))
    P = dict(nx.all_pairs_dijkstra_path_length(T))
    Mt = np.array([[P[a][b] for b in range(len(M))] for a in range(len(M))])
    return T, Mt
T, MT = nj(DI, namesI)
iu = np.triu_indices(N + 1, 1)
summary["nj_tree_stress"] = float(np.sqrt(((DI[iu] - MT[iu]) ** 2).sum() / (DI[iu] ** 2).sum()))
summary["nj_tree_corr"] = float(np.corrcoef(DI[iu], MT[iu])[0, 1])
summary["mds2_corr"] = float(np.corrcoef(DI[iu], np.linalg.norm(Xs[2][:, None] - Xs[2][None], axis=2)[iu])[0, 1])

# ---------- clusters ----------
Z = linkage(squareform(DI, checks=False), "average")
summary["cophenetic_corr_average"] = float(cophenet(Z, squareform(DI, checks=False))[0])
clus = {}
for t in (0.2, 0.3, 0.4):
    lab = fcluster(Z, t, "distance"); groups = {}
    for nm, l in zip(namesI, lab): groups.setdefault(int(l), []).append(short.get(nm, nm))
    clus[t] = sorted(groups.values(), key=len, reverse=True)
summary["clusters_average_linkage"] = clus

# ---------- chains ----------
ix = {n: i for i, n in enumerate(namesI)}
chains = {}
chains["odd cycles to K2"] = {c: float(DI[ix[c], ix["K2"]]) for c in ["K3", "C5", "C7", "C9", "C11"]}
chains["odd cycles to K3"] = {c: float(DI[ix[c], ix["K3"]]) for c in ["K2", "C5", "C7", "C9", "C11"]}
chains["K_n to K_inf"] = {f"K{k}": float(DI[ix[f"K{k}"], ix["K_inf"]]) for k in range(2, 7)}
chains["consecutive K_n"] = {f"K{k}-K{k+1}": float(DI[ix[f"K{k}"], ix[f"K{k+1}"]]) for k in range(2, 6)}
circline = sorted([n for n in names if chic(n) is not None], key=chic)
chains["circular line order"] = [(n, chic(n)) for n in circline]
chains["circular line consecutive d"] = {f"{a}-{b}": float(DI[ix[a], ix[b]]) for a, b in zip(circline, circline[1:])}
# is the circular line (sorted by chi_c) a geodesic-like path? sum of consecutive vs end-to-end
chains["circular line path length"] = float(sum(DI[ix[a], ix[b]] for a, b in zip(circline, circline[1:])))
chains["circular line K2-K6"] = float(DI[ix["K2"], ix["K6"]])
# nearest neighbours
nnb = {}
for i, n in enumerate(namesI):
    o = np.argsort(DI[i]); nnb[short.get(n, n)] = [(short.get(namesI[j], namesI[j]), round(float(DI[i, j]), 4)) for j in o[1:4]]
summary["nearest"] = nnb
summary["chains"] = chains

# intrinsic dimension: correlation dimension estimate from pair-count slope
dd = DI[iu]; rs = np.quantile(dd, [0.05, 0.1, 0.2, 0.3, 0.5])
Cr = [np.mean(dd < r) for r in rs]
slope = np.polyfit(np.log(rs), np.log(Cr), 1)[0]
summary["correlation_dimension"] = float(slope)

# ---------- Hasse diagram of the hom order ----------
Hg = nx.DiGraph(); Hg.add_nodes_from(range(N))
for i in range(N):
    for j in range(N):
        if i != j and hom[i, j] and not hom[j, i]: Hg.add_edge(i, j)
Hasse = nx.transitive_reduction(Hg)
summary["hasse_edges"] = Hasse.number_of_edges()
summary["comparable_pairs"] = int(Hg.number_of_edges())

# ---------- strata by clique number ----------
om = np.array([omega[n] for n in names] + [np.inf]); chiA = np.array([chi[n] for n in names] + [np.nan])
summary["corr_mds_axis1_vs_1/omega"] = float(abs(np.corrcoef(X2[:, 0], 1 / om)[0, 1]))
summary["corr_smacof_axes_vs_1/omega"] = [float(abs(np.corrcoef(Xs[2][:, k], 1 / om)[0, 1])) for k in range(2)]
tf = [i for i in range(N) if omega[names[i]] == 2]; tri = [i for i in range(N) if omega[names[i]] >= 3]
summary["omega2_vs_omega3plus_min_d"] = float(DI[np.ix_(tf, tri)].min())
summary["within_omega2_max_d"] = float(DI[np.ix_(tf, tf)].max())
summary["within_omega3plus_max_d"] = float(DI[np.ix_(tri, tri)].max())
for nm_, S_ in (("omega2", tf), ("omega3plus", tri)):
    M_ = DI[np.ix_(S_, S_)]; b_ = deltas(M_)
    summary[f"delta_{nm_}"] = dict(n=len(S_), max=float(b_[:, 0].max()), diam=float(M_.max()),
                                   rel=float(b_[:, 0].max() / M_.max()), mean_rel=float((2 * b_[:, 0] / np.maximum(b_[:, 1], 1e-12)).mean()))
    P_ = rng.random((len(S_), 2)); E_ = np.linalg.norm(P_[:, None] - P_[None], axis=2); E_ *= M_.max() / E_.max()
    eb = deltas(E_); summary[f"delta_{nm_}"]["euclid2_baseline_rel"] = float(eb[:, 0].max() / E_.max())
# does d respect the order: is d(G,H) small mostly for comparable pairs?
comp = np.array([[hom[i, j] or hom[j, i] for j in range(N)] for i in range(N)])
iuN = np.triu_indices(N, 1)
summary["mean_d_comparable"] = float(D[iuN][comp[iuN]].mean()); summary["mean_d_incomparable"] = float(D[iuN][~comp[iuN]].mean())
json.dump(summary, open(f"{HERE}/summary.json", "w"), indent=1, default=str)

# ---------- data for HTML ----------
col = {"complete": "#d62728", "odd cycle": "#1f77b4", "circular clique": "#17becf", "random core (n<=8)": "#7f7f7f",
       "Moebius ladder": "#9467bd", "wheel": "#ff7f0e", "Mycielski": "#2ca02c",
       "named (Kneser/Petersen/Clebsch/Chvatal)": "#8c564b", "ideal": "#000000"}
famI = [fam[n] for n in names] + ["ideal"]
X3s = Xs[3]
world = dict(names=[short.get(n, n) for n in namesI], full=namesI, family=famI,
             n=[L[n][0] for n in names] + [None], m=[len(L[n][1]) for n in names] + [None],
             chi=[chi[n] for n in names] + [None], omega=[omega[n] for n in names] + [None],
             chic=[chic(n) for n in names] + [None],
             D=np.round(DI, 6).tolist(), Dlo=None, exact=[[bool(R[(a, b)]["exact"]) if (a, b) in R else (a == b or "K_inf" in (a, b))
                                                       for b in namesI] for a in namesI] if False else None,
             rho=np.round(np.pad(rho, ((0, 1), (0, 1))), 6).tolist(),
             hasse=[[int(a), int(b)] for a, b in Hasse.edges()],
             mds2=np.round(Xs[2], 5).tolist(), iso2=np.round(XI, 5).tolist(), mds3=np.round(X3s, 5).tolist(),
             summary=summary, colors=col)
ex = []
for a in namesI:
    row = []
    for b in namesI:
        if a == b or "K_inf" in (a, b): row.append(True)
        else:
            i, j = names.index(a), names.index(b); row.append(bool(hi[i, j] - lo[i, j] < 1e-6 and hi[j, i] - lo[j, i] < 1e-6))
    ex.append(row)
world["exact"] = ex
json.dump(world, open(f"{HERE}/world_data.json", "w"))

# ---------- plots ----------
lbl = [short.get(n, n) for n in namesI]
lbl = [("Mob12=K12/5" if l.startswith("Mobius12") else l) for l in lbl]
def scatter(ax, X, title, arrows=True):
    if arrows:
        for a, b in Hasse.edges():
            ax.annotate("", xy=X[b], xytext=X[a], arrowprops=dict(arrowstyle="->", color="#bbbbbb", lw=0.6))
    for f, c in col.items():
        idx = [i for i in range(N + 1) if famI[i] == f]
        if idx: ax.scatter(X[idx, 0], X[idx, 1], c=c, s=40, label=f, zorder=3, edgecolor="white", lw=0.5)
    for i in range(N + 1):
        ax.annotate(lbl[i], X[i], fontsize=6.5, xytext=(3, 3), textcoords="offset points", zorder=4)
    ax.set_title(title, fontsize=10); ax.set_aspect("equal")
fig, ax = plt.subplots(figsize=(11, 10))
scatter(ax, Xs[2], f"Metric MDS (SMACOF) of d on {N} cores + K_inf; stress {smacof[2]:.3f}; arrows = Hasse diagram of G->H")
ax.legend(fontsize=7, loc="best"); fig.tight_layout(); fig.savefig(f"{HERE}/mds2.png", dpi=150); plt.close(fig)
fig, ax = plt.subplots(figsize=(11, 10))
scatter(ax, XI, f"Isomap (k=6) of d, optimally scaled; stress {summary['stress_isomap2_raw']:.3f}")
fig.tight_layout(); fig.savefig(f"{HERE}/isomap2.png", dpi=150); plt.close(fig)
fig = plt.figure(figsize=(10, 9)); ax = fig.add_subplot(projection="3d")
for f, c in col.items():
    idx = [i for i in range(N + 1) if famI[i] == f]
    if idx: ax.scatter(X3s[idx, 0], X3s[idx, 1], X3s[idx, 2], c=c, s=30, label=f)
for i in range(N + 1): ax.text(*X3s[i], lbl[i], fontsize=6)
ax.set_title(f"3D metric MDS, stress {smacof[3]:.3f}"); fig.savefig(f"{HERE}/mds3.png", dpi=150); plt.close(fig)
# heatmap ordered by chi then chi_c
order = sorted(range(N + 1), key=lambda i: (chi.get(namesI[i], 99) if i < N else 99, chic(namesI[i]) or 0 if i < N else 0, lbl[i]))
fig, ax = plt.subplots(figsize=(12, 11))
im = ax.imshow(DI[np.ix_(order, order)], cmap="viridis")
ax.set_xticks(range(N + 1)); ax.set_yticks(range(N + 1))
ax.set_xticklabels([lbl[i] for i in order], rotation=90, fontsize=6.5); ax.set_yticklabels([lbl[i] for i in order], fontsize=6.5)
fig.colorbar(im, shrink=0.8); ax.set_title("d(G,H), sorted by chromatic number then circular chromatic number")
fig.tight_layout(); fig.savefig(f"{HERE}/heatmap.png", dpi=150); plt.close(fig)
# spectrum + delta + Shepard + dendrogram
fig, axs = plt.subplots(2, 2, figsize=(13, 10))
axs[0, 0].bar(range(len(ev)), ev, color=["#1f77b4" if e > 0 else "#d62728" for e in ev])
axs[0, 0].set_title(f"classical MDS eigenvalues (negative mass {summary['cmds_neg_mass']:.2f})")
axs[0, 1].hist(2 * dl[:, 0] / dl[:, 1], bins=50); axs[0, 1].set_title(
    f"four-point: 2*delta/largest sum per quadruple; max delta={summary['gromov_delta_max']:.3f}, diam={diam:.3f}")
dm = np.linalg.norm(Xs[2][:, None] - Xs[2][None], axis=2)
axs[1, 0].scatter(DI[iu], dm[iu], s=3, label="MDS 2D"); axs[1, 0].scatter(DI[iu], MT[iu], s=3, label="NJ tree", alpha=0.6)
axs[1, 0].plot([0, diam], [0, diam], "k--", lw=0.7); axs[1, 0].legend(); axs[1, 0].set_title("Shepard plot")
axs[1, 0].set_xlabel("d"); axs[1, 0].set_ylabel("embedded distance")
dendrogram(Z, labels=lbl, ax=axs[1, 1], leaf_font_size=6, color_threshold=0.3)
axs[1, 1].set_title(f"average-linkage dendrogram (cophenetic corr {summary['cophenetic_corr_average']:.2f})")
fig.tight_layout(); fig.savefig(f"{HERE}/diagnostics.png", dpi=150); plt.close(fig)
print(json.dumps({k: v for k, v in summary.items() if k not in ("nearest",)}, indent=1, default=str))
# ---------- circular line plot ----------
fig, ax = plt.subplots(figsize=(10, 5.5))
xs = [chic(n) for n in circline]
for ref, c in (("K2", "#1f77b4"), ("K3", "#2ca02c"), ("K4", "#9467bd"), ("K_inf", "#000000")):
    ax.plot(xs, [DI[ix[n], ix[ref]] for n in circline], "o-", ms=4, color=c, label=f"d(K_x, {ref})")
ax.step(xs[1:], [DI[ix[a], ix[b]] for a, b in zip(circline, circline[1:])], where="post", color="#d62728", alpha=0.6,
        label="d to previous landmark (left jump)")
for x, n in zip(xs, circline): ax.annotate(short.get(n, n).replace("Mobius12=", ""), (x, -0.02), fontsize=6, rotation=90, ha="center", va="top")
ax.set_xlabel("circular chromatic number x"); ax.set_ylabel("d"); ax.set_ylim(-0.12, 0.62); ax.legend(fontsize=8)
ax.set_title("The circular line inside the map")
fig.tight_layout(); fig.savefig(f"{HERE}/circular_line.png", dpi=150); plt.close(fig)
