# Famous open problems through the lens of |G,H|

Exploration from 2026-09-22. Three classical problems are recast in terms of the
non-homomorphism factor |G,H| (minimum number of edges of G to delete so that G → H).
Status labels: **Theorem** = proof below, **Conjecture** = supported by data only.
No literature search has been done yet; some statements may already be known.

---

## 1. Jaeger's Petersen Colouring Conjecture

**Reformulation.** A cubic graph G has a Petersen colouring (a map E(G) → E(P) sending
each vertex star onto a vertex star of the Petersen graph P) **iff L(G) → L(P)**.
Since P has no triangles, every triangle of L(P) is a vertex star. Jaeger's conjecture is
therefore: |L(G), L(P)| = 0 for every bridgeless cubic G.

**Theorem 1.** For every simple cubic graph G, |L(G), L(P)| ≥ ℓ(G), where ℓ(G) is the
number of leaves of the bridge-block tree (2-edge-connected pieces incident with exactly
one bridge; ℓ = 0 if G is bridgeless).

*Proof.*
1. Let S ⊆ E(L(G)) and φ: L(G) − S → L(P). Call v ∈ V(G) *good* if none of the three
   L(G)-edges between edges at v lies in S. For good v, φ(∂v) is a triangle of L(P),
   hence a star ∂w of P.
2. P has exactly 6 perfect matchings and every edge lies in exactly 2 of them.
3. Let e be a bridge and X one side. From 3|X| = 2|E(X)| + 1, |X| is odd.
4. Suppose every vertex of X is good. For a perfect matching M of P, the set φ⁻¹(M)
   meets every x ∈ X in exactly one edge, so |X| = 2|φ⁻¹(M) ∩ E(X)| + [φ(e) ∈ M].
   Since |X| is odd, φ(e) ∈ M for all 6 matchings. This contradicts step 2.
5. So every leaf block contains a bad vertex. In a simple graph, distinct vertices own
   disjoint sets of L(G)-edges, so |S| ≥ ℓ(G). ∎

**Conjecture 1.** |L(G), L(P)| = ℓ(G) for every simple cubic G. Jaeger's conjecture is
the case ℓ = 0.

*Evidence:*
- Equality holds for all 45,974 connected cubic graphs with n ≤ 18
  (`data/jae_*.txt`; n=10–18 counts: 19, 85, 509, 4060, 41301).
- Equality also holds for 7 hand-built graphs with 3–6 leaf blocks, n ≤ 40
  (`data/leafy.*`, built by `scripts/build.py`). Here the upper bound comes from
  local search and the lower bound from Theorem 1.

*Upper-bound sketch (conditional on Jaeger):*
- For a leaf block B attached at x: suppress x, Petersen-colour B′, give x's two B-edges
  the image of the merged edge. This costs 1 broken L-edge at x.
- For an internal block: attach a cubic tree gadget to its attachment vertices. This
  keeps the block bridgeless, and its colouring then needs no bad vertex.
- Subtrees are aligned with each other using edge-transitivity of Aut(P).
- Open issue: suppression or gadgets can create parallel edges, and a multigraph with
  parallel edges has no Petersen colouring.

---

## 2. Quantitative Hedetniemi

**Theorem 2.** For all graphs G, H, K:

    |G×H, K| ≤ min( 2|E(H)|·|G,K| , 2|E(G)|·|H,K| ).

*Proof.* The projection G×H → G sends exactly 2|E(H)| edges onto each edge of G.
Apply the argument of Lemma `lem:nhf_bound` (paper.tex). ∎

Since |E(G×H)| = 2|E(G)||E(H)|, the ratio form is ρ(G×H,K) ≤ min(ρ(G,K), ρ(H,K)),
where ρ(G,K) = |G,K|/|E(G)|.

**Theorem 3.** For odd p ≤ q, |C_p × C_q, K₂| = 2p.

*Proof.*
1. The upper bound is Theorem 2.
2. For the lower bound, take closed walks i ↦ (g_i, h+i), i = 0..q−1, where g moves ±1
   in C_p with (q+p)/2 steps of +1. These are odd q-cycles.
3. The automorphisms of C_p × C_q act transitively on its edges, so the orbit of one
   such cycle covers every edge equally often.
4. Uniform weights on that orbit give a fractional odd-cycle packing of value
   2pq/q = 2p. Every edge set whose deletion makes the graph bipartite meets every odd
   cycle, so at least 2p edges are needed. ∎

**Conjecture 2.** Equality holds in Theorem 2 for K = K₂ and K = K₃. It fails for large k,
because Shitov's counterexample to Hedetniemi gives a left side of 0 with both factors
non-k-colourable. The K₃ case would strengthen El-Zahar–Sauer.

*Evidence (exact computation):*

| target | pairs, all with equality |
|---|---|
| K₂ | C3×C3, C3×C5, C5×C5, C3×C7, C5×C7, C7×C7, K4×C5, K4×K4, C5×W5, K5×C3, K5×C5, W5×W5, K4×W5, C9×C5, C3×C9 |
| K₃ | K4×K4 (12), K4×W5 (12), K4×K5 (20), K5×K5 (40), K4×W7 (12), K4×Grötzsch (12) |

Reproduce with `explore prod A B k` (graph names: `Kn`, `Cn`, `Wn` = wheel with n rim
vertices, `Mk` = Mycielski, `P`).

---

## 3. Pentagon Problem (Nešetřil): do cubic graphs of large girth map to C₅?

Exact |G,C₅| for all connected cubic graphs of girth ≥ 5 (`data/c5_*.txt`):

| n | #graphs | distribution of \|G,C₅\| (value: count) | girth ≥ 6 not mapping to C₅ |
|---|---|---|---|
| 10 | 1 | 2:1 (Petersen) | 0 |
| 12 | 2 | 1:1, 2:1 | 0 |
| 14 | 9 | 0:2, 1:5, 2:2 | 0 |
| 16 | 49 | 0:11, 1:29, 2:9 | 0 |
| 18 | 455 | 0:93, 1:266, 2:95, 3:1 | 0 |
| 20 | 5783 | 0:1155, 1:3511, 2:1105, 3:12 | 6 of 32 |
| 22 | 90938 | 0:18671, 1:58038, 2:14194, 3:34, 4:1 | 116 of 385 |

- The largest ratio |G,C₅|/|E| is **2/15, attained only by the Petersen graph** (n ≤ 22).
- **McGee graph** (girth 7, the (3,7)-cage) and **Coxeter graph** (girth 7) both have
  |G,C₅| = 2. This was confirmed by an independent solver (`scripts/verify.py`) as well
  as by `explore`. Tutte–Coxeter (girth 8) is bipartite. So the Pentagon conjecture needs
  girth ≥ 8. This is probably known; check the literature.
- 27 of 30 random connected non-bipartite girth-6 cubic graphs on 60 vertices map to C₅;
  the other 3 have |G,C₅| = 1 (`data/hg_c5.txt`).

**Conjecture 3.** Every cubic graph of girth ≥ 5 satisfies |G,C₅| ≤ (2/15)|E(G)|, with
equality only for disjoint unions of Petersen graphs. For comparison, Bondy–Locke gives
|G,K₂| ≤ |E|/5 for triangle-free subcubic graphs.

---

## Next steps

1. Prove the upper bound in Conjecture 1 unconditionally for graphs whose bridgeless
   pieces are 3-edge-colourable.
2. Attack Conjecture 2 for K₂ with fractional odd-cycle packings, generalising Theorem 3.
3. Literature check: Max C₅-colouring of subcubic graphs; C₅-colourability of the McGee
   and Coxeter graphs; Petersen colourings of graphs with bridges.

---

## Reproduction

```bash
cd open_problems/solver && cargo build --release    # depends on ../../parameter_fast_check
E=./target/release/explore
# Pentagon: |G,C5| for all cubic girth>=5 graphs on n vertices (-t triangle-free, -f C4-free)
nauty-geng -cq -d3 -D3 -tf 20 | $E batch C5 > ../data/c5_20.txt
python3 ../scripts/girth.py ../data/c5_20.txt       # breakdown by girth
# Jaeger: |L(G),L(P)| and #bridges for all connected cubic graphs
nauty-geng -cq -d3 -D3 16 | $E jaeger > ../data/jae_16.txt
python3 ../scripts/leaves.py ../data/jae_16.txt     # compares with #leaf blocks
(cd .. && python3 scripts/build.py) && $E jaeger_ub < ../data/leafy.g6   # hand-built graphs; upper bounds only
# Hedetniemi: |A x B, K_k|
$E prod K4 W5 3
python3 ../scripts/verify.py                        # independent C5 check (Petersen, McGee, Coxeter)
```

Data line formats:
- `c5_*.txt`: `graph6 |G,C5| |E|`
- `jae_*.txt`: `graph6 |L(G),L(P)| #bridges`
- `hg_c5.txt`: `name girth= |G,C5|`
- Larger files are gzipped; use `zcat`.

Solver (`solver/src/solver.rs`): min-conflicts local search for an upper bound, then
exact branch-and-bound with BFS vertex order and first-vertex symmetry breaking when the
target is vertex-transitive. It uses `Graph`/`from_graph6` from `parameter_fast_check`
(so at most 64 vertices, which limits line graphs to n ≤ 42).
