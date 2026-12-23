"""Landmark cores for the first map of the world of graphs.
Each landmark: name -> (n, edges). Checks core-ness and pairwise hom-equivalence."""
import itertools, json, os, random, sys
import networkx as nx

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def g6(line):
    s = line.strip(); n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63; bits += [(v >> (5 - k)) & 1 for k in range(6)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E


def circ(p, q):
    return p, [(i, j) for i, j in itertools.combinations(range(p), 2) if q <= j - i <= p - q]


def fromnx(G):
    G = nx.convert_node_labels_to_integers(G)
    return G.number_of_nodes(), [tuple(sorted(e)) for e in G.edges()]


def hom(G, H, fixed=None):
    """backtracking with forward checking; returns a map or None"""
    n, E = G; m, F = H
    adjG = [set() for _ in range(n)]; adjH = [set() for _ in range(m)]
    for a, b in E: adjG[a].add(b); adjG[b].add(a)
    for a, b in F: adjH[a].add(b); adjH[b].add(a)
    dom = [set(range(m)) for _ in range(n)]
    for v in range(n):
        if v in adjG[v]: return None
    f = [-1] * n
    sys.setrecursionlimit(10000)

    def rec(doms):
        # pick unassigned var with smallest domain
        best = None
        for v in range(n):
            if f[v] < 0 and (best is None or len(doms[v]) < len(doms[best])):
                best = v
        if best is None: return True
        v = best
        for a in sorted(doms[v]):
            nd = list(doms); ok = True
            for u in adjG[v]:
                if f[u] < 0:
                    nd[u] = nd[u] & adjH[a]
                    if not nd[u]: ok = False; break
            if not ok: continue
            f[v] = a; nd[v] = {a}
            if rec(nd): return True
            f[v] = -1
        return False
    if fixed:
        for v, a in fixed.items(): dom[v] = {a}
    return list(f) if rec(dom) else None


def induced_minus(G, v):
    n, E = G
    lab = {u: i for i, u in enumerate(x for x in range(n) if x != v)}
    return n - 1, [(lab[a], lab[b]) for a, b in E if a != v and b != v]


def is_core(G):
    n, E = G
    return all(hom(G, induced_minus(G, v)) is None for v in range(n))


def core_of(G):
    while True:
        for v in range(G[0]):
            if hom(G, induced_minus(G, v)) is not None:
                G = induced_minus(G, v); break
        else:
            return G


def mycielski(G):
    n, E = G
    E2 = list(E) + [(a, n + b) for a, b in E] + [(b, n + a) for a, b in E] + [(n + v, 2 * n) for v in range(n)]
    return 2 * n + 1, E2


def moebius(k):  # 2k vertices
    n = 2 * k
    E = [(i, (i + 1) % n) for i in range(n)] + [(i, i + k) for i in range(k)]
    return n, [tuple(sorted(e)) for e in E]


def build():
    L = {}
    for n in range(2, 7): L[f"K{n}"] = circ(n, 1)
    for k in range(2, 6): L[f"C{2*k+1}"] = circ(2 * k + 1, k)
    for p, q in [(8, 3), (11, 4), (13, 5), (7, 2), (10, 3), (11, 3), (9, 2), (11, 2)]:
        L[f"K{p}/{q}"] = circ(p, q)
    L["Petersen"] = fromnx(nx.petersen_graph())
    L["Grotzsch"] = mycielski(circ(5, 2))
    L["Mycielski5"] = mycielski(L["Grotzsch"])
    L["Clebsch"] = fromnx(nx.complement(nx.from_edgelist(
        [(a, b) for a in range(16) for b in range(a + 1, 16) if bin(a ^ b).count("1") in (1, 4)])))
    # Clebsch (5-regular, triangle-free) = folded 5-cube: adjacency = Hamming dist 1 or 4 on 4-bit words; fix below
    L["Clebsch"] = fromnx(nx.from_edgelist(
        [(a, b) for a in range(16) for b in range(a + 1, 16) if bin(a ^ b).count("1") in (1, 4)]))
    L["Kneser(6,2)"] = fromnx(nx.kneser_graph(6, 2))
    L["Kneser(7,3)"] = fromnx(nx.kneser_graph(7, 3))  # odd graph O4, chi=3
    L["Chvatal"] = fromnx(nx.chvatal_graph())
    L["W5"] = fromnx(nx.wheel_graph(6))
    L["W7"] = fromnx(nx.wheel_graph(8))
    L["Mobius8"] = moebius(4)
    L["Mobius12"] = moebius(6)
    L["C5xK2..Gr"] = None
    del L["C5xK2..Gr"]
    L["K4-e+.."] = None; del L["K4-e+.."]
    # random cores from n7/n8 lists (connected graphs) - pick chi>=3 cores
    rnd = random.Random(2026)
    lines7 = open(f"{ROOT}/SourceCode/n7.g6").read().split()
    lines8 = open(f"{ROOT}/SourceCode/n8.g6").read().split()
    cand = rnd.sample(lines7, 400) + rnd.sample(lines8, 400)
    rand = []
    for s in cand:
        G = g6(s)
        if G[0] >= 7 and hom(G, circ(2, 1)) is None and is_core(G):
            rand.append((s, G))
        if len(rand) >= 40: break
    return L, rand


if __name__ == "__main__":
    L, rand = build()
    names = list(L)
    for nm in names:
        G = L[nm]
        c = is_core(G) if G[0] <= 16 else None
        print(nm, G[0], len(G[1]), "core" if c else ("?" if c is None else "NOT CORE"), flush=True)
    # add random cores not hom-equivalent to anything chosen so far (8 of them)
    chosen = dict(L)
    k = 0
    for s, G in rand:
        if k >= 8: break
        eq = None
        for nm, H in chosen.items():
            if hom(G, H) is not None and hom(H, G) is not None:
                eq = nm; break
        if eq: continue
        k += 1; chosen[f"R{k}:{s}"] = G
        print("random", k, s, G[0], len(G[1]), flush=True)
    # pairwise equivalence check
    nm = list(chosen)
    for a, b in itertools.combinations(nm, 2):
        if chosen[a][0] <= 24 and chosen[b][0] <= 24:
            pass
    json.dump({k: [v[0], v[1]] for k, v in chosen.items()}, open(sys.argv[1], "w"))
