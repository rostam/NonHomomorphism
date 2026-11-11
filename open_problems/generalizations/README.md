# Generalizations of the paper's results (2026-11-10)

Five generalizations of theorems in `Paper/paper.tex`. Each has a complete proof below and
a numerical check in `verify.rs` (`rustc -O verify.rs && ./verify`, sections
`cart blow line lin gamma tensor`).

**Status.** G1–G4 are formalized in `lean/NonHom` (files `Packing`, `Cartesian`,
`CliquePartition`, `Blowup`; no `sorry`, standard axioms only) and all five are in
`Paper/paper.tex` (`thm:packing`, `thm:cartesian`, `thm:blowup`, `thm:line_general`,
`prop:balanced`). Not formalized: G4a part 3 (Euler tour), the cited existence theorems for
equitable edge colourings, G5, and the computed examples.

Notation: `D(n,r) = C(n,2) - t(n,r)` is the Turán deficit, `ω(H)` the clique number,
`μ(φ,e)` the load of `φ` on the edge `e`.

| # | Result | Generalizes | New? |
|---|--------|-------------|------|
| G1 | Weighted transfer bound | every lower bound in the paper | unifying lemma, easy |
| G2 | Cartesian products are additive for hom-idempotent targets | `thm:hamming` | target-general form not found in the literature |
| G3 | Blow-ups scale by `t²` for every target | `thm:tensor_arc`, `thm:Kn_clique` | folklore for K₂ |
| G4 | Line graphs of **all** graphs; clique-partitioned graphs | `thm:line`, `thm:line_exact`, `thm:triangular` | K₂ case is Guruswami 1999; all `r`, all targets is new here |
| G5 | One balanced factor balances a Cartesian product | `thm:cube` torus remark, open question 2 | not found |

---

## G1. Weighted transfer bound

**Theorem G1.** Let `φ_i : F_i → G` be homomorphisms and `w_i ≥ 0` weights with
`Σ_i w_i μ(φ_i, e) ≤ 1` for every edge `e` of `G`. Then for every `H`

    |G,H|  ≥  Σ_i w_i |F_i,H|.

*Proof.* Let `G − S → H` with `|S| = |G,H|`. The edges of `F_i` that `φ_i` sends into `S`
form a deletion set for `F_i`, so `|F_i,H| ≤ Σ_{e∈S} μ(φ_i,e)`. Multiply by `w_i` and sum:
`Σ_i w_i |F_i,H| ≤ Σ_{e∈S} Σ_i w_i μ(φ_i,e) ≤ |S|`. ∎

One map with `w = 1/μ(φ)` is the paper's transfer bound (`lem:nhf_bound`). Every lower
bound in the paper is an instance:

| Paper result | Family `F_i → G` | weight |
|---|---|---|
| `thm:hamming`, `thm:line`, `thm:square_cycle` | the edge-disjoint cliques / triangles | 1 (or 1/2) |
| `thm:edge_transitive` | `σ∘φ`, `σ ∈ Aut(G)` | `|E(G)| / (|Aut(G)| |E(F)|)` |
| `thm:folded`, `thm:CpCq` | the closed walks of length `n`, `q` | 1/2, 1/q |
| `thm:tensor_arc` | the graphs `g ↦ (g, φ(g))`, `φ ∈ Hom(G,H)` | `2|E(H)| / |Hom(G,H)|` |

The best bound of this type is a linear program (fractional packing of obstructions), so
G1 is also a certificate format: a list of weighted maps proves a lower bound that a
checker can verify edge by edge.

---

## G2. Cartesian products

Call `K` *hom-idempotent* if `K □ K → K` (Larose, Laviolette and Tardif 1998). Every
Cayley graph `Cay(Γ, C)` whose connection set is closed under conjugation is
hom-idempotent via `(a,b) ↦ ab`: `(ab)⁻¹(a'b) = b⁻¹(a⁻¹a')b ∈ C` and `(ab)⁻¹(ab') = b⁻¹b' ∈ C`.
This covers all Cayley graphs on abelian groups: `K_r`, odd cycles, circulants, cubes,
Hamming graphs.

**Theorem G2.** For all graphs `G`, `H`, `K`:

    |G □ H, K|  ≥  |V(H)|·|G,K| + |V(G)|·|H,K|,

with equality whenever `K` is hom-equivalent to a hom-idempotent graph.

*Proof.* The `|V(H)|` copies of `G` and `|V(G)|` copies of `H` are edge-disjoint; apply G1
with weights 1. For equality we may assume `m : K □ K → K`. Take optimal `G − S → K` and
`H − T → K`. Then `(G − S) □ (H − T) → K □ K → K`, and `(G−S) □ (H−T)` is `G □ H` minus
`|V(H)||S| + |V(G)||T|` edges. ∎

More generally `|G□H,K| ≤ |V(H)||G,K'| + |V(G)||H,K'|` for every hom-idempotent `K' → K`.

**Corollaries.**

1. *Powers.* `|G^{□d}, K| = d |V(G)|^{d-1} |G,K|`.
2. *Mixed Hamming graphs (HyperX with unequal dimensions).* For `ω(H) = r` and
   `N = n_1⋯n_d`:
   `|K_{n_1} □ ⋯ □ K_{n_d}, H| = Σ_i (N/n_i) D(n_i, r)`.
   (Upper bound through `K_r ⊆ H`; lower bound from the cliques, which only needs `ω(H)=r`.)
   `thm:hamming` is the case `n_1 = ⋯ = n_d`.
3. *Tori of any dimension.* For odd `m`:
   `|C_{n_1} □ ⋯ □ C_{n_d}, C_m| = Σ_{i : n_i odd, n_i < m} N/n_i`, and
   `|…, K_2| = Σ_{i : n_i odd} N/n_i`.
4. *Prisms and stacks.* `|G □ K_2, K| = 2|G,K|`, `|G □ P_L, K| = L|G,K|`,
   `|G □ C_L, K| = L|G,K| + |V(G)||C_L,K|` (for `K` with an edge).
   So stacking layers of a frustrated lattice adds ground-state energies exactly, for
   Potts targets `K_q` and for every clock-model target (circulant).
5. *The hypothesis is needed.* The Petersen graph is not hom-idempotent:
   `|P,P| = |K_2,P| = 0` but `|P □ K_2, P| = 4` (exhaustive search). Indeed `P □ K_2 → P`
   would give automorphisms `f,g` of the core `P` with `f(x) ~ g(x)` for all `x`, i.e. a
   permutation `σ ∈ S_5` with `σ(A) ∩ A = ∅` for every 2-set `A`, which does not exist.

*Checks.* 420 random pairs × 7 targets (`K2,K3,K4,C5,C7,C7(1,2),C9(1,2)`): 0 mismatches
(224 with full lower-bound search). Named: `C3□C5, C5□C5, C3□C7, P□K2, P□C3, K4□K4, C5□K4`
into all 7 targets, e.g. `|P□K2,C5| = 4`, `|P□C3,C5| = 16`, `|C5□K4,K3| = 5`.

---

## G3. Blow-ups

`G[t]` replaces every vertex by `t` independent copies (the lexicographic product
`G[\bar K_t]`).

**Theorem G3.** `|G[t], K| = t² |G,K|` for every `K`.

*Proof.* The projection `G[t] → G` has all loads `t²`, so `≤` is the transfer bound. The
`t^n` sections (one copy per vertex) are copies of `G`, and each edge of `G[t]` lies in
`t^{n-2}` of them; G1 with weight `t^{2-n}` gives `≥ t^n t^{2-n} |G,K|`. ∎

**Corollary.** For `ω(H) = r`: `|K_{n×t}, H| = t² D(n,r)` for the complete multipartite
graph with `n` parts of size `t`; `t = 2` is the cocktail-party graph. So `|·,K|/|E|` is a
blow-up invariant for every target.

*Checks.* 520 (graph, t, target) triples incl. target `P`: 0 mismatches.

---

## G4. Line graphs of arbitrary graphs, and clique-partitioned graphs

**Theorem G4 (clique partitions).** Let `E(G)` be partitioned into cliques `Q_1,…,Q_N`
and let `ω(H) = r`. Then

    |G,H|  ≥  Σ_i D(|Q_i|, r),

with equality if some `c : V(G) → {1..r}` is equitable on every `Q_i`. For `H = K_r` this
condition is also necessary.

*Proof.* G1 with `|K_s,H| = D(s,r)` (`thm:Kn_clique`). An `r`-colouring has
`Σ_c C(n_c,2) ≥ D(|Q_i|,r)` monochromatic pairs in `Q_i`, with equality iff equitable. ∎

For `r = 2`, `H = K_2` this is Guruswami's lemma (*Maximum cut on line and total graphs*,
Discrete Appl. Math. 92, 1999). The extension to all `r` and all targets of clique number
`r` is what the paper's Hamming and line-graph theorems have in common.

**Theorem G4a (line graphs, no regularity).** Let `G` be any graph with degrees `d_v`.

1. `|L(G),H| ≥ Σ_v D(d_v, r)` for `ω(H) = r`.
2. Equality holds for every such `H` when `G` has an equitable `r`-edge-colouring (each
   colour occurs `⌊d_v/r⌋` or `⌈d_v/r⌉` times at each `v`). Such colourings exist when
   `G` is bipartite (de Werra 1971) or when `r ∤ d_v` for all `v` (Hilton–de Werra 1994).
3. For `r = 2` and connected `G`:
   `|L(G),K_2| = Σ_v ⌊(d_v−1)²/4⌋ + [all d_v even and |E(G)| odd]`.
   For every triangle-free `H` with an edge the value lies between the sum and this.

*Proof of 3.* Add a vertex joined to all odd-degree vertices (if any), take an Euler
circuit starting there, and colour its edges alternately. Every vertex is balanced, except
the start when the circuit is odd; that only happens when there are no odd vertices and
`|E|` is odd, and then the start has split `(a+1, a−1)`, costing one extra pair.
Conversely, if all degrees are even and every vertex is balanced, colour class 0 has
`Σ_v d_v/4 = |E|/2` edges, so `|E|` is even. ∎

This removes the hypotheses of `thm:line` (regular, balanced colouring given) and contains
`thm:triangular`: `K_n` is Eulerian with an odd number of edges exactly when `n ≡ 3 (mod 4)`.
The `+1` is not target-general in general (`G = C_7`: `|L(C_7),C_5| = 0`), which is why the
`K_n` question (open question 5) is special.

**Application: diluted frustrated magnets.** A site-diluted kagome, checkerboard or
pyrochlore lattice (any boundary) is `L(G)` for a subgraph `G` of the bipartite honeycomb,
square or diamond lattice. By 2, its ground-state energy for *every* target of clique
number `r` is the local count `Σ_v D(d_v, r)`: a tetrahedron with 4, 3, 2 remaining spins
costs 2, 1, 0 for `r = 2` and 1, 0, 0 for `r = 3`. `cor:lattices` is the undiluted case.

**More clique-partitioned families (G4).**
- *Latin square graphs* `LS(L)` (cells adjacent when they share a row, column or symbol):
  `3n` cliques `K_n`. If `L` has an orthogonal mate (e.g. the cyclic square, `n` odd),
  colouring by the mate's symbol mod `r` gives `|LS(L),H| = 3n D(n,r)` for all `ω(H)=r`.
  Without a mate it can fail: cyclic `n = 4` gives 24, 12 for `r = 2,3` (the bound) but
  `|LS, K_4| = 4 > 0`.
- *Nets, block graphs of resolvable designs (Kirkman systems), line graphs of affine
  planes*: line graphs of resolvable linear hypergraphs, same formula with the resolution
  as colouring.
- *Sudoku graph* (9×9): rows and columns alone give `|Sud,H| ≥ 162` for `ω(H) = 3`, and the
  colouring `(i + ⌊j/3⌋) mod 3` attains it.

*Checks.* 366 graphs (≤ 7 vertices, ≤ 16 edges, incl. `K_3..K_7`): formula 3 holds in all,
12 Eulerian-odd cases; with target `C_5` the `+1` persists in 9 and disappears in 3.
For `r = 3, 4`: equality in all 109 / 196 graphs satisfying a hypothesis of 2; when both
hypotheses fail, equality still held in 244 / 147 graphs and failed in 13 / 23, with excess
at most 1 / 2.

---

## G5. One balanced factor balances the product

Let `m ≥ 3` be odd. Call `g : H → C_m` *perfectly balanced* if all colour classes have the
same size and all loads are equal. For regular `H`, equal classes suffice
(`thm:regular_oddcycle`). Examples: `C_m`, `C_{km}`, `K_3` (`m = 3`), `C_{3a} □ C_{3b}`.

**Theorem G5.** If `H` has a perfectly balanced map to `C_m`, then for every graph
`G → C_m` (regular or not)

    γ(G □ H, C_m) = |E(G □ H)| / m,

the pigeonhole bound, and the product again has a perfectly balanced map.

*Proof.* For `f : G → C_m` put `F(x,y) = f(x) + g(y)` in `Z_m`. The load of `{a,a+1}` is
`Σ_b n^g_b L^f_{a−b} + Σ_b n^f_b L^g_{a−b}`. With `n^g_b = |V(H)|/m` and
`L^g_b = |E(H)|/m` this is `(|V(H)||E(G)| + |V(G)||E(H)|)/m` for every `a`. The classes of
`F` have size `Σ_b n^f_b n^g_{a−b} = |V(G)||V(H)|/m`. ∎

So `γ(G □ K_3, K_3) = |E(G)| + |V(G)|` for every 3-colourable `G`, e.g.
`γ(P □ K_3, K_3) = 25`, although `γ(P,K_3) = 6` misses pigeonhole. This gives a large
class of answers to open question 2.

*Checks.* `P, C_7, W_5, K_{2,3}` times `C_3`, and `C_7, C_9` times `C_5`: the factor loads
are uneven (e.g. `[6,0,0]` for `K_{2,3}`), the product loads are constant.

---

## Negative result (open question 8)

No counterexample to tightness of the Hedetniemi bound was found for vertex-transitive,
non-arc-transitive second factors: `K_3, C_5, C_7` times the prism, `C_7(1,2)`, `C_8(1,2)`,
`C_9(1,3)`, `C_10(1,2)` all attain `min(2|E(H)||G,K_2|, 2|E(G)||H,K_2|)`.

## References

- V. Guruswami, Maximum cut on line and total graphs, Discrete Appl. Math. 92 (1999) 217–221.
- B. Larose, F. Laviolette, C. Tardif, On normal Cayley graphs and hom-idempotent graphs,
  European J. Combin. 19 (1998) 867–881.
- D. de Werra, Equitable colorations of graphs, RAIRO 5 (1971) 3–8.
- A. J. W. Hilton, D. de Werra, A sufficient condition for equitable edge-colourings of
  simple graphs, Discrete Math. 128 (1994) 179–201.
