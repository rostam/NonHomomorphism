"""Pairwise rho(G,H) for landmark cores by column generation (reuses sep2.rho_bounds).
Output: rho.jsonl lines {G,H,lo,hi,time,exact}. Resumable."""
import json, os, sys, time, random, itertools
from multiprocessing import Pool
import networkx as nx
sys.path.insert(0, "/home/rostam/kara/NonHomomorphism/open_problems/metric_topology")
import sep2

HERE = os.path.dirname(os.path.abspath(__file__))
L = json.load(open(f"{HERE}/landmarks.json"))
OUT = f"{HERE}/rho.jsonl"
TLIM = float(os.environ.get("TLIM", 20))

_aut = {}
def auts(nm):
    if nm not in _aut:
        n, E = L[nm]
        G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(map(tuple, E))
        gens = []
        for k, m in enumerate(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()):
            gens.append([m[i] for i in range(n)])
            if k > 6000: break
        orb = {0}
        for g in gens: orb.add(g[0])
        _aut[nm] = (gens, len(orb) == n)
    return _aut[nm]


def job(pair):
    a, b = pair
    random.seed(hash(pair) & 0xffff)
    G = L[a]; H = L[b]
    gG, _ = auts(a); _, vtH = auts(b)
    t0 = time.time()
    lo, hi, info = sep2.rho_bounds((G[0], [tuple(e) for e in G[1]], gG), (H[0], [tuple(e) for e in H[1]], None),
                                   vt=vtH, restarts=30, tlim=TLIM, maxit=300)
    return dict(G=a, H=b, lo=float(lo), hi=float(hi), time=time.time() - t0,
                exact=bool(hi - lo < 1e-6), orbits=len(info["orbits"]), w=info["w"], gap=bool(info.get("gap", False)))


if __name__ == "__main__":
    done = set()
    if os.path.exists(OUT):
        for line in open(OUT):
            r = json.loads(line); done.add((r["G"], r["H"]))
    names = list(L)
    pairs = [(a, b) for a in names for b in names if a != b and (a, b) not in done]
    # cheap first: small source x small target
    pairs.sort(key=lambda p: L[p[0]][0] * L[p[1]][0] * len(L[p[0]][1]))
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    with Pool(nproc) as P, open(OUT, "a") as f:
        for k, r in enumerate(P.imap_unordered(job, pairs)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if r["time"] > 5 or not r["exact"]:
                print(f"{k}/{len(pairs)} {r['G']}->{r['H']} [{r['lo']:.5f},{r['hi']:.5f}] {r['time']:.1f}s", flush=True)
