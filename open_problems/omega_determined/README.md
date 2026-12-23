# When does |G,H| depend only on ω(H)? (Nov 28, 2026)

Write e = e(G), mc_r(G) for the max r-cut of G (so |G,K_r| = e − mc_r(G)), and ex(G,K_{r+1})
for the largest number of edges in a K_{r+1}-free subgraph of G.

## Theorem Ω1 (the exact range over a clique-number class)

For every graph G and every r ≥ 1,

  min{|G,H| : ω(H) = r} = e − ex(G, K_{r+1})   and   max{|G,H| : ω(H) = r} = e − mc_r(G).

*Proof.*
1. **Upper bound.** K_r → H, so |G,H| ≤ |G,K_r| = e − mc_r(G).
2. **Lower bound.** A kept subgraph F maps into H, so ω(F) ≤ r.
3. **Lower endpoint attained.** Take F ⊆ G to be K_{r+1}-free with ex(G,K_{r+1}) edges, and set
   H = F ⊔ K_r. Then ω(H) = r and F → H.
4. The maximum is attained at H = K_r. (Whether every value in between occurs is not claimed.)

**Corollary Ω1′ (characterization).** |G,H| = |G,K_r| for every H with ω(H) = r **if and only if**
ex(G, K_{r+1}) = mc_r(G). That condition says some largest K_{r+1}-free subgraph of G is r-partite.
Call such a G **r-Turán**. In that case

  |G,H| = e(G) − ex(G, K_{r+1}) = e(G) − mc_r(G)   for every H with ω(H) = r.

This is a known extremal notion, but its meaning for |G,H| appears to be new:
- **Turán's theorem is exactly the statement that K_n is r-Turán.** This recovers the paper's
  Theorem `thm:Kn_clique`.
- **Random graphs.** DeMarco and Kahn
  ([arXiv:1501.01340](https://arxiv.org/abs/1501.01340)) proved that above
  p = C·n^{−2/(r+2)}(log n)^{2/((r+2)(r−1))}, G(n,p) is r-Turán with high probability. The threshold is
  sharp up to C. For r = 2 this is Mantel's theorem for random graphs. Brightwell, Panagiotou and Steger
  proved it earlier for p > n^{−c}. Consequently:

  > **w.h.p. |G(n,p), H| = |G(n,p), K_r| simultaneously for all H with ω(H) = r.**

  Below the threshold this fails, because edges lying in no K_{r+1} must be kept.

## Theorem Ω2 (clique-decomposition principle)

Let E(G) be partitioned into the edge sets of cliques Q₁,…,Q_m, of sizes q_i.
1. For every H with ω(H) ≤ r, |G,H| ≥ Σ_i ( C(q_i,2) − t(q_i,r) ).
2. |G,K_r| equals this sum **iff** there is a map V(G) → [r] that is equitable on every Q_i. In that
   case G is r-Turán, so |G,H| equals the sum for **every** H with ω(H) = r.

*Proof.*
1. A kept subgraph F has ω(F) ≤ r, so F ∩ Q_i is K_{r+1}-free. By Turán's theorem it has at most
   t(q_i,r) edges.
2. An r-colouring keeps exactly t(q_i,r) edges of Q_i iff it is equitable on Q_i. This is the
   uniqueness case of Turán's theorem.
3. If mc_r(G) equals the sum, then mc_r(G) ≤ ex(G,K_{r+1}) ≤ Σ_i t(q_i,r) = mc_r(G). The middle
   inequality is Turán's theorem applied clique by clique. So G is r-Turán.

Note that (1) does **not** need every K_{r+1} of G to lie inside some Q_i.

## Theorem Ω3 (closure properties)

For r ≥ 2:
1. **Blocks.** G is r-Turán iff every block (2-connected component) of G is.
   - Every K_{r+1} with r+1 ≥ 3 lies inside one block, and the blocks partition E(G).
   - Optimal colourings of the blocks can be permuted so that they agree at cut vertices.
2. **Cartesian products.** G □ G′ is r-Turán iff both G and G′ are. Moreover
   |G□G′, H| = |V(G′)|·|G,H| + |V(G)|·|G′,H| for every H with ω(H) = r when both are r-Turán.
   - Every clique of size ≥ 3 lies in a fibre, and the fibres partition the edges, so ex adds up.
   - The colouring c(x) + c′(y) mod r restricts to a colour-permuted copy of an optimal colouring
     on every fibre, so mc_r adds up as well.

## What this unifies

| Paper result | Explanation |
|---|---|
| `thm:Kn_clique`: \|K_n,H\| = C(n,2) − t(n,r) | Turán: K_n is r-Turán |
| `thm:hamming`: \|H(d,n),H\| | H(d,n) = K_n^{□d}; Ω3(2) and Turán |
| `thm:line_exact`, `thm:line_general`, diluted lattices | Ω2 with Q_i = vertex stars; an equitable edge-colouring is the equitable map |
| `cor:tensor_complete`: \|K_n×K_b,H\| | Ω2 with a decomposition of K_n×K_b into b(b−1) copies of K_n |
| G(n,p) | DeMarco–Kahn |

**Parity corrections are of two different kinds.** Here is the computation for L(K_n)
(`lkn_gap.py`, ILP):

| r | n | star bound n·t(n−1,r) | ex(L(K_n),K_{r+1}) | mc_r | Turán gap |
|---|---|---|---|---|---|
| 2 | 4…10 | 8, 20, 36, 63, 96, 144, 200 | 8, 20, 36, **62**, 96, 144, 200 | 8, 20, 36, **62**, 96, 144, 200 | 0 |
| 3 | 4…10 | 12, 25, 48, 84, 128, 189, 270 | same | same | 0 |
| 4 | 5 | 30 | 30 | 28 | **2** |

- **r = 2, n ≡ 3 (mod 4):** L(K_n) *is* 2-Turán, at least for n ≤ 10. (For n = 10 the ILP hit its time limit, but mc₂ = 200 equals the star bound, which is an upper bound on ex, so the value is forced.) The +1 correction is **not** a
  Turán gap. It comes from the triangles of K_n, which push even ex(L(K_n),K₃) below the star bound.
  - So the paper's `thm:triangular` extends: for n ≤ 10, |L(K_n),H| = n⌊(n−2)²/4⌋ + [n ≡ 3 mod 4] for
    **every** triangle-free H with an edge, not only for H = K₂.
  - **Conjecture Ω4:** L(K_n) is 2-Turán for all n.
- **r ≥ 3:** K_n's triangles lie in no K_{r+1} with r+1 ≥ 4, so ex equals the star bound. The paper's
  exceptional term (r/2)·[n odd, r ∣ n−1, (n−1)/r odd] is then **exactly the Turán gap**. It can only
  occur for even r: when r is odd, n = rq+1 with q odd is even.
  - Example: L(K₅) (the complement of the Petersen graph) is not 4-Turán. Its gap is 2, so
    |L(K₅),H| takes every value 0, 1, 2 as H ranges over graphs with ω(H) = 4.

## Exhaustive data (`turan_scan.py`, `genuine.py`; connected graphs from `SourceCode/n*.g6`)

| n | graphs | not 2-Turán | not 3-Turán | "genuine" not 2-Turán | "genuine" not 3-Turán |
|---|---|---|---|---|---|
| 5 | 21 | 1 | 0 | 0 | 0 |
| 6 | 112 | 4 | 1 | 0 | 0 |
| 7 | 853 | 53 | 20 | 1 | 1 |
| 8 | 11117 | 954 | 552 | 25 | 13 |

- **Genuine** means 2-connected with every edge in some K_{r+1}. This rules out the trivial reason for
  failing, which is a K_{r+1}-free piece of chromatic number > r.
- Every genuine example on ≤ 8 vertices has **gap exactly 1**.
- The theorem was also checked directly on all graphs with n ≤ 7: |G,C₅| always lies in the Ω1 interval.

**The smallest genuine examples** are cones:
- r = 2: K₁ ∨ S(2,2), the apex joined to the double star with two leaves at each centre (7 vertices).
- r = 3: K₂ ∨ C₅ (7 vertices).

For cones this can be computed by hand. For a forest T,

  ex(K₁∨T, K₃) = e(T) + α(T)   and   mc₂(K₁∨T) = e(T) + max_B ( |B| − e(T[B]) − e(T[V∖B]) ).

For S(2,2), e(T) = 5 and α = 4, so ex = 9. The best B gives only 3, so mc₂ = 8 and the gap is 1.

## Open
1. Conjecture Ω4: L(K_n) is 2-Turán for every n.
2. A structural characterization of r-Turán graphs. Deciding it is likely hard, since both sides are
   NP-hard to compute. Good sufficient conditions beyond Ω2 and Ω3 would still be useful, for example
   for strongly regular or Kneser-type sources.
3. The weighted analogue for the ratio metric: when is s(G,H) = s(G,K_r) for all H with ω(H) = r?
   It is the same question with weights, and it holds iff G is "weighted r-Turán".
