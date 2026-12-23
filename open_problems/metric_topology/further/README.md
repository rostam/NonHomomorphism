# Further structure of the ratio metric (Nov 2026)

This follows `../README.md` (T0–T11, C1). Notation is the same: s = 1 − ρ, d = 1 − s(G,H)s(H,G),
q = −log s, and D(G,H) = max(q(G,H), q(H,G)). On graphs with an edge, s > 1/2, so d ≤ 2D and
D ≤ 4d. D is therefore uniformly equivalent to d, and the two metrics have the same completion.

One tool is used throughout: **minimax.** By von Neumann's theorem,

  ρ(G,H) = max_w min_f (broken w-weight)/w(E) = min_μ max_{e∈E(G)} P_{f∼μ}(f breaks e),

where μ ranges over probability distributions on maps V(G) → V(H). A mixed strategy μ with
max_e P(e broken) = ρ(G,H) is called *optimal*.

Status labels used below: **[proof]** means a complete argument is written here; **[Lean]** means it is
also formalized in `lean/NonHom/NonHom/Topology.lean`; **[computed]** means numerical evidence only.

---

## 1. Lattice structure (direction 3)

**Theorem L1 (the lattice operations are Lipschitz).** [proof] For all graphs:

1. s(G⊔G', H⊔H') ≥ min(s(G,H), s(G',H')), hence D(G⊔G', H⊔H') ≤ max(D(G,H), D(G',H')).
2. s(G×G', H×H') ≥ s(G,H)·s(G',H'), hence D(G×G', H×H') ≤ D(G,H) + D(G',H').
3. s(Z, G×G') ≥ s(Z,G)·s(Z,G'), and s(G⊔G', Z) = min(s(G,Z), s(G',Z)).

*Proof.*
1. ρ(G⊔G', X) = max(ρ(G,X), ρ(G',X)), since a weighting splits over components. Also
   ρ(G, H⊔H') ≤ ρ(G,H), because the target only grew.
2. Take optimal strategies μ for (G,H) and μ' for (G',H'), drawn independently. Play the product map
   (u,u') ↦ (f(u), f'(u')). A product edge over (e, e') is kept iff f keeps e and f' keeps e'. That has
   probability ≥ s(G,H)·s(G',H').
3. Use z ↦ (f(z), f'(z)) with f, f' independent, by the same argument. The second identity is (1).

**Corollary L2 (the completion is a distributive lattice with continuous operations).** [proof]
- ⊔ and × extend uniformly continuously to the completion.
- Define x ≤ y iff q(x,y) = 0. This is a closed partial order. Antisymmetry holds because
  q(x,y) = q(y,x) = 0 forces d = 0.
- ⊔ is the join and × is the meet. Upper bound: q(G, G⊔G') = 0. Least: q(G⊔G', Z) = max(q(G,Z), q(G',Z)).
  Lower bound: q(G×G', G) = 0. Greatest: q(Z, G×G') ≤ q(Z,G) + q(Z,G'). All of these pass to limits.
- Distributivity holds on the dense set of cores, so it holds everywhere.
- **K_∞ is the top element**, since q(G, K_∞) = lim q(G, K_n) = 0. K₁ is an isolated bottom element.

**Proposition L3 (quantitative adjunction; exponentials).** [proof] For finite graphs G, K, H:

  ρ(G×K, H) ≤ ρ(K, H^G) ≤ 2e(G)·ρ(G×K, H).

Consequently ρ(H₁^G, H₂^G) ≤ 2e(G)·ρ(H₁, H₂). So for fixed finite G, H ↦ H^G is Lipschitz on
{H : G ↛ H}; there H^G is loopless.

*Proof.*
- A map g: K → H^G is the same thing as φ: G×K → H, with φ(u,k) = g(k)(u).
- The K-edge kl is kept iff all 2e(G) product edges over it are kept.
- Left inequality: a product edge breaks only if its K-edge breaks.
- Right inequality: apply the union bound to an optimal strategy for G×K → H.
- For the corollary, put K = H₁^G. Evaluation gives G×H₁^G → H₁, so ρ(G×H₁^G, H₂) ≤ ρ(H₁,H₂).

Open: is x ↦ H^x continuous in the exponent? The constant 2e(G) suggests it may not be.

## 2. Total disconnectedness, and T1 made sharp (direction 5, part 1)

**Theorem U1 (up-sets are clopen).** [proof, Lean `one_le_rdist_mul_card_of_hom`]
If G → K and G ↛ H, then d(K,H) ≥ 1/e(G).
- *Proof:* s(K,H) ≤ s(G,H), because s(G,K)s(K,H) ≤ s(G,H) and s(G,K) = 1. Then apply T1.
- So ↑G = {K : G → K} is closed. By T1 it is open. Hence **(Cores, d) is totally disconnected**:
  any two inequivalent cores are separated by a clopen up-set.
- In the completion, q(G,·) takes values in {0} ∪ [−log(1 − 1/e(G)), ∞]. By continuity the gap
  survives in the limit, so C_G = {x : q(G,x) = 0} is clopen in the completion too.
- Open: whether these sets separate all points of the completion, i.e. whether the completion is
  totally disconnected.

**Theorem U2 (gap pairs: no midpoints, and the sharp radius in T1).** [proof; the key step is Lean
`rdist_le_max_of_gap`]
For a core H with an edge, let μ(H) = min{ρ(H,K) : H ↛ K}.
- *Why the minimum is attained:* ρ(H,K) depends only on which spanning subgraphs of H map to K.
  There are finitely many such families, so finitely many values.
- By T1, μ(H) ≥ 1/e(H).
- Let G* attain the minimum and set G' = G*×H. Then G' → H and H ↛ G'. Also ρ(H,G') ≥ ρ(H,G*),
  so G' attains the minimum as well.

Then:
1. d(G',H) = μ(H). For **every** point x of the completion, max(d(G',x), d(x,H)) ≥ d(G',H).
   - If H → x, then d(G',x) ≥ ρ(x,G') ≥ ρ(H,G') = μ.
   - Otherwise d(x,H) ≥ ρ(H,x) ≥ μ.
   - The inequality extends to limits by continuity.
2. **Sharp T1:** B(H, μ(H)) ⊆ ↑H, and μ(H) is the largest radius for which this holds, since G'
   lies at distance exactly μ(H) and outside ↑H.
3. **The completion is not a length space.** It has no approximate midpoints: an ε-midpoint of
   (G', H) with ε < μ/2 cannot exist. Every core with an edge is the endpoint of such a gap.
4. *Edge-transitive cores* (K_n, odd cycles, Kneser graphs, Petersen): G' = H − e works and
   μ(H) = 1/e(H). The reason is that mixing over Aut(H) breaks each edge with probability 1/e(H).
   For example, d(K_{n−1}, K_n) = 1/C(n,2). No point is within less than that of both.

## 3. Nowhere locally compact (direction 4)

**Theorem N1.** [proof, modulo the written-out T11] **No point of the completion other than the
isolated K₁ has a compact neighbourhood.** This includes every finite core, every K_α and K_∞.

*Proof.*
1. **The bad set is closed.** The set U of points that have a compact neighbourhood is open: if B(x,r)
   has compact closure, so does B(y, r/2) for every y ∈ B(x, r/2). It is therefore enough to show
   that points without a compact neighbourhood are dense.
2. **T11 extended past unions.** Let Y be a vertex-transitive core and G any core with Y ↛ G. Then G⊔Y
   has no compact neighbourhood.
   - Use T11's chains S = S_Y. By L1(1), d(G⊔Y, G⊔S(G_m)) ≤ 2·D(Y, S(G_m)) = O(1/L).
   - For separation, take any map S(G_m) → G⊔S(G_l). A chain Γ contains a copy of Y, so it cannot
     map into G, and a chain split across the two components is broken.
   - So the unbroken chains realise the same reachability graph W' as in T11, which is loopless with
     ω(W') ≤ ω(Y). T7 then gives ρ(S(G_m), G⊔S(G_l)) ≥ (1/ω(Y) − o(1))/|E(Γ)|.
3. **Density.** For a finite core G with an edge, let a/b = ω_c(G). It is a maximum: Zhu,
   *Circular perfect graphs*, JGT 2005, cited in Bachoc–Pêcher–Thiéry; checked here for random graphs on
   ≤ 6 vertices by `omega_c_test.py`. Take Y = K_x with rational x ↓ a/b. Then K_x ↛ G, and
   d(G, G⊔K_x) = ρ(K_x, G) ≤ ρ(K_x, K_{a/b}) ≤ b(1 − a/(bx)) → 0 by T3. Finite cores are dense in
   the completion, and K₁ is isolated.

This also closes **T5's caveat**: ω_c is attained, with numerator ≤ |V(G)|.

**Correction to T11.** "Girth ≥ 20" is not enough in general. The bounded-region argument needs the
union of ω(Y)+1 copies of Γ in S(G_l) to project onto an acyclic part of G_l. The X-diameter of that
union is ≤ 3(ω(Y)+1)+2, so girth(G_l) ≥ 6ω(Y)+12 suffices. Everything else in T11 checks out:
- the repair: z′ of a random copier moves to a neighbour of the far terminal's image, so ≤ r edges
  break, each with probability ≤ 1/L;
- the clique argument, which composes with the retraction S(forest) → Y.

## 4. Graph limits and compactifications (direction 1)

**Negative result.** d cannot be continuous with respect to graphon convergence in either
direction:
- d is invariant under homomorphic equivalence, so K_{n,n} and K₂ are at distance 0;
- adding a disjoint C₅ (o(n²) edges) moves d by 1/5.

The natural limit theory is not graphons but profiles:

**Theorem P1 (the ground-state bound; T7 generalized).** [proof] Let U_G = W_G/p_G be the
normalized graphon of G (density p_G). Let E_H(W) be the ground-state value
sup_φ 2Σ_{ab∈E(H)} ∫_{φ⁻¹a×φ⁻¹b} W over measurable partitions φ, and let k = |V(H)|. Then

  s(G,H) ≤ E_H(U_G) ≤ E_H(W) + 2e(H)·δ_□(U_G, W).

*Proof.*
- The unit weighting gives the first inequality. For step graphons the fractional optimum equals the
  integral one, because the objective is multilinear in the rows of a fractional colouring.
- Each of the e(H) terms moves by ≤ 2‖·‖_□.
- E_H(1) = 1 − 1/ω(H) by Motzkin–Straus.
- The expander mixing lemma gives ‖U_G − 1‖_□ ≤ λ/d. This recovers T7 with constant k² in place of k.

So **any** sparse sequence that converges in normalized cut distance to W has
limsup s(G_n,H) ≤ E_H(W). Deleting the o(e) short cycles of sparse W-random graphs also makes the odd
girth tend to ∞. That makes the target profile equal to that of K₂.

**Theorem P2 (profile compactification).** [proof] Let δ(x,y) = Σ_T 2^{−|T|}(|s(T,x) − s(T,y)| +
|s(x,T) − s(y,T)|), summed over finite test graphs T. Its completion 𝒫 is compact metrizable.
1. The identity map extends to a continuous **injection** from the d-completion into 𝒫. Injectivity:
   the Yoneda identity T0 extends to limits, q(x,y) = sup_T [q(T,y) − q(T,x)]. This uses T = G_n with
   G_n → x.
2. That injection is not an embedding. The T8 family has no d-Cauchy subsequence but converges in 𝒫
   to a **ghost** point whose source profile is that of K_∞ (s(ghost,H) = 1 − 1/ω(H)) and whose
   target profile is that of K₂.
3. A ghost is not in the d-completion. By T0 the target profile alone determines a point, which would
   force ghost = K₂. But the source profiles differ: s(·,K₂) is 1/2 versus 1.
4. P1 produces more ghosts. For example, sparse high-girth W_{K₃}-random graphs have source value
   s(·,K₂) = 2/3, so they give a ghost distinct from T8's.

## 5. Conjecture C1 and the circular line (direction 2)

**Lemma C2 (Cayley and line forms).** [proof; checked by `checks.py` for k < 30 and by `lines.py`]
1. K_{(3k−1)/k} ≅ Cay(Z_{3k−1}, {r : r ≡ 1 mod 3}), via index m ↦ vertex km, since 3k ≡ 1.
2. Equivalently, cut the cycle to get the **ordered line graph** L_N on {0,…,N−1}, where x<y are
   adjacent iff y − x ≡ 1 (mod 3). Then L_n ≡ K_{x_k} with k = ⌊(n+1)/3⌋. The C1 sequence is
   therefore exactly the chain L₂ ⊂ L₃ ⊂ ⋯ of 3-coloured ordered lines.
3. **Phase rule** for a map f: L_N → L_M: put g(x) = f(x) − x (mod 3). An edge x<y is kept iff
   f(x) ≠ f(y), and g(y) = g(x) when f goes up on the pair, while g(y) = g(x)+1 when f goes down.
   In lifted form: lifted values u and u+Δ are adjacent iff Δ + ⌊Δ/M⌋ ≡ 1 (mod 3) and M ∤ Δ
   (`keep_rule.py`).

So C1 says: **every map L_{6b−1} → L_{3b−1} breaks a fixed positive fraction of some fixed weighting,
uniformly in b.**

**The scaling limit.** Rescale lengths by b: source circle 6, target circle 3. Down-steps of f flip
the phase of every long edge spanning them. So a positive density of down-steps loses about 2/3 of
the long edges. Optimal maps are therefore:
- climbing with slope ≥ 1, using steps from {1, 4, 7, …};
- with finitely many macroscopic drops;
- with lattice-level "patterns" that can break short classes.

The limit game has short classes as **atoms** (lattice classes Q+c, c = O(1)) and long classes as a
continuum D̃ ∈ (0,3]. A two-strategy toy version gives the value 1/8:
- "degree-2" maps break class D̃ with probability D̃/6;
- floor maps break 1/6 of class Q.

The true values are lower, so intermediate patterns matter. Computing the homogenized game, which
is finite-dimensional once the pattern period is bounded, is the concrete route to proving C1 and
finding the limit constant.

**Data** [computed, exact unless noted] for d(i, k·i) = ρ(K_{(3ki−1)/(ki)}, K_{(3i−1)/i}):

| k \ i | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 2 | 0.2000 | 0.1364 | 0.1222 | 0.1132 | 0.1074 | see `exact_6_rerun.txt` |
| 3 | 0.2000 | 0.1629 | 0.1481 | | | |
| 4 | 0.2273 | 0.1788 | | | | |

(`scaling.txt` holds any further entries that finished.) Every column decreases in i. Every row
increases in k, towards ρ(K₃-type) values. For fixed k the decrease slows in the same way as for
k = 2, so the data are consistent with a positive limit g(k) for each k, with C1 being g(2) > 0. They
do not prove it.

## Files
- `omega_c_test.py`: ω_c is attained at numerator ≤ |V| (random graphs, n ≤ 6).
- `quotient_test.py`: identifying two non-adjacent vertices of K_{p/q} leaves a graph that receives
  K of the right Farey parent (p ≤ 14). This is the inductive step of an attainment proof. The
  floor-map case is proved when t ≤ p − 2q + 1, and the triangle case when t ≥ 3q − p. The middle
  range is only computed.
- `checks.py`, `keep_rule.py`, `lines.py`: Lemma C2.
- `product_check.py`: brute-force sanity check of L1(2) (tiny case only; the proof is the argument above).
- `scaling.py` → `scaling.txt`; `../sep3.py 6` → `exact_6_rerun.txt`.
- Lean: `one_le_rdist_mul_card_of_hom` (U1) and `rdist_le_max_of_gap` (the key step of U2), in
  `lean/NonHom/NonHom/Topology.lean`. `lake build` passes.

## Open after this round
1. Is the completion totally disconnected? (Cores are.)
2. Is x ↦ H^x continuous?
3. C1, via the homogenized game in §5.
4. Characterize μ(H) = min{ρ(H,K) : H ↛ K} for cores that are not edge-transitive. Is it always
   attained by some H − e?
