"""Brute-force checks of the weighted and signed statements (Paper, Section 4).

  W1  vertex-weighted blow-up:   |G[t], K| = |G, K|_w  with  w(uv) = t_u t_v
  W2  weighted Cartesian additivity with fibre scalings, for hom-idempotent K
  W3  clique partitions with one weight per clique (line graphs of bipartite graphs)
  S1  frustration index of a signed graph = |G_sigma, K_2|, positive edges subdivided
  S2  switching: a signature switching-equivalent to all-negative has frustration |G, K_2|

Everything is exhaustive over all maps V(G) -> V(K), so the graphs are tiny.
"""
from __future__ import annotations

import itertools
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "benchmarks"))
from instances import (Graph, complete, cycle, line_graph, norm_edges, petersen,  # noqa: E402
                       random_bipartite, turan_deficit)


def wnhf(n, wedges, k_n, k_edges):
    """min over maps f of the total weight of edges not mapped to edges of K."""
    adj = [[False] * k_n for _ in range(k_n)]
    for a, b in k_edges:
        adj[a][b] = adj[b][a] = True
    best = None
    for f in itertools.product(range(k_n), repeat=n):
        cost = 0
        for (u, v), w in wedges.items():
            if not adj[f[u]][f[v]]:
                cost += w
                if best is not None and cost >= best:
                    break
        else:
            best = cost
    return best


def unit(g: Graph):
    return {e: 1 for e in g.edges}


def check_blowup(rng):
    for g, name in [(cycle(5), "C5"), (complete(4), "K4"), (Graph(4, [(0, 1), (1, 2), (2, 0), (2, 3)]), "paw")]:
        for target, tname in [(complete(2), "K2"), (complete(3), "K3"), (cycle(5), "C5")]:
            for _ in range(3):
                t = [rng.randint(1, 3) for _ in range(g.n)]
                if sum(t) > 10:
                    continue
                off = [sum(t[:v]) for v in range(g.n)]
                be = [(off[u] + i, off[v] + j) for u, v in g.edges for i in range(t[u]) for j in range(t[v])]
                lhs = wnhf(sum(t), {e: 1 for e in norm_edges(be)}, target.n, target.edges)
                rhs = wnhf(g.n, {(u, v): t[u] * t[v] for u, v in g.edges}, target.n, target.edges)
                assert lhs == rhs, (name, tname, t, lhs, rhs)
    print("W1 blow-up with vertex multiplicities: ok")


def check_cartesian(rng):
    for g, h in [(cycle(3), cycle(3)), (cycle(3), Graph(3, [(0, 1), (1, 2)])), (complete(4), complete(2))]:
        for target in [complete(2), complete(3), cycle(5)]:
            if g.n * h.n > 9 and target.n > 3:
                continue
            wg = {e: rng.randint(1, 4) for e in g.edges}
            wh = {e: rng.randint(1, 4) for e in h.edges}
            a = [rng.randint(1, 3) for _ in range(h.n)]      # scaling of the G-fibre at y
            b = [rng.randint(1, 3) for _ in range(g.n)]      # scaling of the H-fibre at x
            idx = lambda x, y: x * h.n + y
            we = {}
            for (x, x2), w in wg.items():
                for y in range(h.n):
                    we[tuple(sorted((idx(x, y), idx(x2, y))))] = a[y] * w
            for (y, y2), w in wh.items():
                for x in range(g.n):
                    we[tuple(sorted((idx(x, y), idx(x, y2))))] = b[x] * w
            lhs = wnhf(g.n * h.n, we, target.n, target.edges)
            rhs = sum(a) * wnhf(g.n, wg, target.n, target.edges) + sum(b) * wnhf(h.n, wh, target.n, target.edges)
            assert lhs == rhs, (lhs, rhs)
    print("W2 weighted Cartesian additivity with fibre scalings: ok")


def check_clique_weights(rng):
    for seed in range(4):
        bg = random_bipartite(3, 3, 0.7, seed)
        if not 3 <= bg.m <= 9:
            continue
        cv = [rng.randint(1, 5) for _ in range(bg.n)]
        inc = [[] for _ in range(bg.n)]
        for i, (u, v) in enumerate(bg.edges):
            inc[u].append(i); inc[v].append(i)
        we = {}
        for v in range(bg.n):
            for p in itertools.combinations(inc[v], 2):
                we[p] = cv[v]
        deg = bg.degrees()
        for r in (2, 3):
            lhs = wnhf(bg.m, we, r, complete(r).edges)
            rhs = sum(cv[v] * turan_deficit(deg[v], r) for v in range(bg.n))
            assert lhs == rhs, (seed, r, lhs, rhs)
    print("W3 line graphs of bipartite graphs with one weight per vertex clique: ok")


def frustration(n, edges, sign):
    best = None
    for s in itertools.product((0, 1), repeat=n - 1):
        s = (0,) + s
        bad = sum(1 for e in edges if (s[e[0]] == s[e[1]]) != (sign[e] > 0))
        best = bad if best is None else min(best, bad)
    return best


def check_signed(rng):
    for g, name in [(petersen(), "P"), (complete(5), "K5"), (cycle(7), "C7")]:
        k2 = wnhf(g.n, unit(g), 2, [(0, 1)])
        for _ in range(4):
            sign = {e: rng.choice((1, -1)) for e in g.edges}
            # subdivide the positive edges
            n2, e2 = g.n, []
            for e in g.edges:
                if sign[e] > 0:
                    e2 += [(e[0], n2), (n2, e[1])]; n2 += 1
                else:
                    e2.append(e)
            fr = frustration(g.n, g.edges, sign)
            if n2 <= 20:
                # |G_sigma, K_2| by enumeration of the original vertices only is the same
                # computation as `frustration`; do the honest one on the subdivided graph
                sub = frustration(n2, norm_edges(e2), {e: -1 for e in norm_edges(e2)})
                assert sub == fr, (name, sub, fr)
            # switching class of the all-negative signature
            x = [rng.choice((1, -1)) for _ in range(g.n)]
            sw = {e: -x[e[0]] * x[e[1]] for e in g.edges}
            assert frustration(g.n, g.edges, sw) == k2, name
    print("S1 frustration = |G_sigma, K_2|, S2 switching invariance: ok")


if __name__ == "__main__":
    rng = random.Random(2026)
    check_blowup(rng)
    check_cartesian(rng)
    check_clique_weights(rng)
    check_signed(rng)
