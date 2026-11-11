"""Certified benchmark instances for minimum-violation K_k-colouring.

Every instance is a graph G together with a number of colours k and the proved
value of |G, K_k|, the minimum number of monochromatic edges over all
k-colourings of V(G).  Equivalently max-k-cut(G) = |E(G)| - |G, K_k|.

The optimum of every instance comes from a theorem of Paper/paper.tex; the
`source` field names it.  Control instances (random regular graphs) have
`opt = None`.

Pure Python, no dependencies.
"""
from __future__ import annotations

import itertools
import random
from dataclasses import dataclass, field
from math import comb


# ----------------------------------------------------------------- utilities

def turan(n: int, r: int) -> int:
    """Number of edges of the Turan graph T(n, r)."""
    q, s = divmod(n, r)
    return comb(n, 2) - s * comb(q + 1, 2) - (r - s) * comb(q, 2)


def turan_deficit(n: int, r: int) -> int:
    """|K_n, K_r| = C(n,2) - t(n,r)."""
    return comb(n, 2) - turan(n, r)


def norm_edges(edges) -> list[tuple[int, int]]:
    out = set()
    for u, v in edges:
        if u == v:
            raise ValueError("loop")
        out.add((u, v) if u < v else (v, u))
    return sorted(out)


@dataclass
class Graph:
    n: int
    edges: list[tuple[int, int]]

    @property
    def m(self) -> int:
        return len(self.edges)

    def degrees(self) -> list[int]:
        d = [0] * self.n
        for u, v in self.edges:
            d[u] += 1
            d[v] += 1
        return d

    def adj(self) -> list[list[int]]:
        a = [[] for _ in range(self.n)]
        for u, v in self.edges:
            a[u].append(v)
            a[v].append(u)
        return a


def relabel(vertices, edges) -> Graph:
    idx = {v: i for i, v in enumerate(vertices)}
    return Graph(len(idx), norm_edges((idx[u], idx[v]) for u, v in edges))


# ------------------------------------------------------------ graph families

def complete(n: int) -> Graph:
    return Graph(n, list(itertools.combinations(range(n), 2)))


def cycle(n: int) -> Graph:
    return Graph(n, norm_edges((i, (i + 1) % n) for i in range(n)))


def petersen() -> Graph:
    e = [(i, (i + 1) % 5) for i in range(5)]
    e += [(i, i + 5) for i in range(5)]
    e += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return Graph(10, norm_edges(e))


def heawood() -> Graph:
    e = [(i, (i + 1) % 14) for i in range(14)]
    e += [(i, (i + 5) % 14) for i in range(0, 14, 2)]
    return Graph(14, norm_edges(e))


def hypercube(d: int) -> Graph:
    return Graph(1 << d, norm_edges((x, x ^ (1 << i)) for x in range(1 << d) for i in range(d)))


def folded_cube(n: int) -> Graph:
    """FQ_n: vertices {0,1}^(n-1), adjacent if they differ in one or in all coordinates."""
    d = n - 1
    full = (1 << d) - 1
    e = [(x, x ^ (1 << i)) for x in range(1 << d) for i in range(d)]
    e += [(x, x ^ full) for x in range(1 << d)]
    return Graph(1 << d, norm_edges(e))


def cartesian(g: Graph, h: Graph) -> Graph:
    def idx(a, b):
        return a * h.n + b
    e = [(idx(a, b), idx(a2, b)) for a, a2 in g.edges for b in range(h.n)]
    e += [(idx(a, b), idx(a, b2)) for a in range(g.n) for b, b2 in h.edges]
    return Graph(g.n * h.n, norm_edges(e))


def tensor(g: Graph, h: Graph) -> Graph:
    def idx(a, b):
        return a * h.n + b
    e = []
    for a, a2 in g.edges:
        for b, b2 in h.edges:
            e.append((idx(a, b), idx(a2, b2)))
            e.append((idx(a, b2), idx(a2, b)))
    return Graph(g.n * h.n, norm_edges(e))


def hamming(d: int, q: int) -> Graph:
    g = complete(q)
    out = g
    for _ in range(d - 1):
        out = cartesian(out, g)
    return out


def blowup(g: Graph, t: int) -> Graph:
    e = [(u * t + i, v * t + j) for u, v in g.edges for i in range(t) for j in range(t)]
    return Graph(g.n * t, norm_edges(e))


def line_graph(g: Graph) -> Graph:
    inc = [[] for _ in range(g.n)]
    for i, (u, v) in enumerate(g.edges):
        inc[u].append(i)
        inc[v].append(i)
    e = [p for lst in inc for p in itertools.combinations(lst, 2)]
    return Graph(g.m, norm_edges(e))


def honeycomb_torus(a: int, b: int) -> Graph:
    """Honeycomb lattice on an a x b torus: 2ab vertices, 3ab edges, bipartite, cubic."""
    def idx(i, j, s):
        return 2 * ((i % a) * b + (j % b)) + s
    e = []
    for i in range(a):
        for j in range(b):
            e += [(idx(i, j, 0), idx(i, j, 1)), (idx(i, j, 0), idx(i - 1, j, 1)),
                  (idx(i, j, 0), idx(i, j - 1, 1))]
    return Graph(2 * a * b, norm_edges(e))


def random_bipartite(a: int, b: int, p: float, seed: int) -> Graph:
    rng = random.Random(seed)
    e = [(i, a + j) for i in range(a) for j in range(b) if rng.random() < p]
    return Graph(a + b, norm_edges(e))


def random_regular(n: int, d: int, seed: int) -> Graph:
    """Random simple d-regular graph: pairing model followed by double-edge switches."""
    rng = random.Random(seed)
    assert n * d % 2 == 0 and d < n
    while True:
        pts = [v for v in range(n) for _ in range(d)]
        rng.shuffle(pts)
        pairs = [(pts[i], pts[i + 1]) for i in range(0, len(pts), 2)]
        if any(u == v for u, v in pairs):
            continue
        if len(norm_edges(pairs)) == len(pairs):
            return Graph(n, norm_edges(pairs))
        if d > 4:
            break
    # dense case: start from a circulant and randomise by switches
    jumps = list(range(1, d // 2 + 1))
    e = {(min(i, (i + j) % n), max(i, (i + j) % n)) for i in range(n) for j in jumps}
    if d % 2:
        e |= {(i, i + n // 2) for i in range(n // 2)}
    e = list(e)
    es = set(e)
    for _ in range(40 * len(e)):
        i, j = rng.randrange(len(e)), rng.randrange(len(e))
        (a, b), (c, dd) = e[i], e[j]
        if rng.random() < 0.5:
            c, dd = dd, c
        if len({a, b, c, dd}) < 4:
            continue
        n1 = (min(a, c), max(a, c))
        n2 = (min(b, dd), max(b, dd))
        if n1 in es or n2 in es:
            continue
        es -= {e[i], e[j]}
        es |= {n1, n2}
        e[i], e[j] = n1, n2
    return Graph(n, sorted(es))


# ---------------------------------------------------------- certified optima

def line_bound(g: Graph, r: int) -> int:
    """sum_v ( C(d_v,2) - t(d_v,r) ): Theorem line_general (1)."""
    return sum(turan_deficit(d, r) for d in g.degrees())


def triangular_opt(n: int, r: int) -> int:
    """|L(K_n), K_r|: Theorem triangular_r."""
    q, s = divmod(n - 1, r)
    exc = (r // 2) if (n % 2 == 1 and s == 0 and q % 2 == 1) else 0
    return n * turan_deficit(n - 1, r) + exc


@dataclass
class Instance:
    name: str
    family: str
    graph: Graph
    k: int
    opt: int | None
    source: str
    naive: int | None = None        # the bound a local/averaging argument gives
    note: str = ""
    meta: dict = field(default_factory=dict)


def certified() -> list[Instance]:
    out: list[Instance] = []

    def add(name, family, g, k, opt, source, naive=None, note=""):
        out.append(Instance(name, family, g, k, opt, source, naive, note))

    P = petersen()
    add("petersen_k2", "edge-transitive", P, 2, 3, "Thm PK2")

    # triangular graphs L(K_n) = J(n,2)
    for n, r in [(7, 2), (7, 3), (7, 6), (9, 4), (10, 3), (11, 2), (11, 5), (13, 4), (15, 2), (19, 2)]:
        g = line_graph(complete(n))
        add(f"LK{n}_k{r}", "triangular", g, r, triangular_opt(n, r), "Thm triangular_r",
            naive=n * turan_deficit(n - 1, r))

    # Hamming graphs
    for d, q, k in [(2, 5, 2), (2, 7, 3), (3, 4, 3), (4, 3, 2), (3, 5, 2), (3, 7, 2), (3, 7, 3)]:
        v = d * q ** (d - 1) * turan_deficit(q, k)
        add(f"H{d}_{q}_k{k}", "hamming", hamming(d, q), k, v, "Thm hamming", naive=v)

    # mixed Hamming graph K_5 [] K_7 [] K_4
    g = cartesian(cartesian(complete(5), complete(7)), complete(4))
    N = 140
    for k in (2, 3):
        v = sum(N // q * turan_deficit(q, k) for q in (5, 7, 4))
        add(f"K5xK7xK4_k{k}", "hamming", g, k, v, "Cor cartesian (1)", naive=v)

    # folded cubes
    for n in (5, 7, 9, 11):
        add(f"FQ{n}_k2", "folded-cube", folded_cube(n), 2, 2 ** (n - 2), "Thm folded")

    # tensor products of odd cycles
    for p, q in [(5, 7), (9, 11), (15, 17), (21, 23)]:
        add(f"C{p}xC{q}_k2", "tensor", tensor(cycle(p), cycle(q)), 2, 2 * p, "Thm CpCq")

    # tori
    for p, q in [(5, 7), (9, 11), (15, 17), (21, 23)]:
        add(f"C{p}boxC{q}_k2", "torus", cartesian(cycle(p), cycle(q)), 2, p + q, "Cor cartesian (2)")

    # line graphs of bipartite regular graphs (corner-sharing lattices)
    for a, b in [(3, 3), (6, 6), (8, 8)]:
        hc = honeycomb_torus(a, b)
        add(f"kagome{a}x{b}_k2", "line-bipartite", line_graph(hc), 2, line_bound(hc, 2),
            "Cor lattices", naive=line_bound(hc, 2))
    for a in (6, 8):
        sq = cartesian(cycle(a), cycle(a))
        for k in (2, 3):
            add(f"checkerboard{a}x{a}_k{k}", "line-bipartite", line_graph(sq), k,
                line_bound(sq, k), "Cor lattices", naive=line_bound(sq, k))
    for d in (4, 5):
        q = hypercube(d)
        for k in (2, 3):
            add(f"LQ{d}_k{k}", "line-bipartite", line_graph(q), k, line_bound(q, k),
                "Thm line_exact", naive=line_bound(q, k))

    # line graphs of random (irregular) bipartite graphs: Corollary diluted
    for a, b, p, seed in [(15, 15, 0.3, 1), (25, 25, 0.2, 2), (40, 40, 0.15, 3)]:
        bg = random_bipartite(a, b, p, seed)
        for k in (2, 3):
            add(f"Lbip{a}_{b}_s{seed}_k{k}", "line-bipartite-irregular", line_graph(bg), k,
                line_bound(bg, k), "Cor diluted", naive=line_bound(bg, k))

    # blow-ups
    for t in (3, 5):
        add(f"petersen[{t}]_k2", "blow-up", blowup(P, t), 2, 3 * t * t, "Thm blowup")
    add("C5[4]_k2", "blow-up", blowup(cycle(5), 4), 2, 16, "Thm blowup")
    add("C7[6]_k2", "blow-up", blowup(cycle(7), 6), 2, 36, "Thm blowup")

    # Cartesian products with Petersen
    add("PboxP_k2", "cartesian", cartesian(P, P), 2, 60, "Thm cartesian")
    add("PboxC5_k2", "cartesian", cartesian(P, cycle(5)), 2, 5 * 3 + 10 * 1, "Thm cartesian")
    add("PboxPboxP_k2", "cartesian", cartesian(cartesian(P, P), P), 2, 900, "Cor cartesian (3)")
    add("PboxK5_k3", "cartesian", cartesian(P, complete(5)), 3, 5 * 0 + 10 * 2, "Thm cartesian")
    return out


def controls() -> list[Instance]:
    """Random regular graphs matched in order and degree to some certified instances."""
    out = []
    for n, d, k, like in [(64, 7, 2, "FQ7"), (256, 9, 2, "FQ9"), (99, 4, 2, "C9xC11"),
                          (255, 4, 2, "C15xC17"), (100, 6, 2, "PboxP"), (125, 12, 2, "H3_5"),
                          (55, 18, 2, "LK11"), (105, 26, 2, "LK15"), (108, 4, 2, "kagome6x6"),
                          (72, 6, 3, "checkerboard6x6")]:
        g = random_regular(n, d, seed=1000 + n + d)
        out.append(Instance(f"rand_n{n}_d{d}_k{k}", "control", g, k, None,
                            f"random {d}-regular control for {like}"))
    return out


def write_rudy(inst: Instance, path: str) -> None:
    """Rudy / Gset format: 'n m' then 'u v w' with 1-based vertices and weight 1."""
    with open(path, "w") as f:
        f.write(f"{inst.graph.n} {inst.graph.m}\n")
        for u, v in inst.graph.edges:
            f.write(f"{u + 1} {v + 1} 1\n")


if __name__ == "__main__":
    for i in certified() + controls():
        print(f"{i.name:28s} n={i.graph.n:5d} m={i.graph.m:6d} k={i.k} opt={i.opt} [{i.source}]")
