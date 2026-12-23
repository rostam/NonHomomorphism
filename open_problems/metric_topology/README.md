# Topology of the ratio metric d on cores

> **Follow-up (Nov 28):** see `further/README.md` — lattice structure, clopen up-sets, gap pairs
> (not a length space), nowhere local compactness of the whole completion, profile compactification,
> a line-graph reformulation of C1, and a correction to T11's girth condition. T5's caveat is resolved
> (ω_c is attained; Zhu 2005).

d(G,H) = 1 − s(G,H)·s(H,G), with s = 1 − ρ and ρ(G,H) = max_w |G,H|_w / w(E(G))
(paper, Thm `ratio_metric`; this is the Färnqvist–Jonsson–Thapper approximability distance).
Notation: our s(G,H) is EFJT's s(H,G).

Code:
- `sep.py`: exact ρ by column generation. The master problem is an LP over Aut(G)-invariant
  edge weights; the oracle is a MILP for weighted Max-H-Col. Validated against EFJT's published
  values s(K2,K_{17/6}) = 322/425 and s(K2,K_{11/4}) = 17/22, and against the paper's ρ(K_n,K_r)
  and ρ(C_{2k+1},K2).
- `sep3.py` + `bb/` (Rust): the same for circular cliques, with a parallel branch-and-bound oracle.
  Its bound is a Viterbi DP along the tight Hamiltonian cycle v ↦ v+q, plus the symmetries
  f(0)=0 and reflection. The result is exact, about 1000× faster than the MILP.
- `certify.py`: a rigorous lower bound ρ ≥ θ·t from a decision B&B at fixed weights.
- At every step, the master value is a rigorous upper bound and the oracle value a rigorous lower bound.

Lean: T1 is formalized in `lean/NonHom/NonHom/Topology.lean` (`one_le_rdist_mul_card`,
`hom_of_rdist_mul_card_lt_one`), and `lake build` passes.

## Proved

**T0 (Kuratowski / Yoneda identity).** On graphs with an edge let q = −log s. Then
q(G,H) = max_T [q(T,H) − q(T,G)], so Ψ(G) = (q(T,G))_T is an isometric embedding of
max(q(G,H), q(H,G)) into ℓ∞, and d_log/2 ≤ ‖Ψ(G) − Ψ(H)‖∞ ≤ d_log.
The source-side profile ψ with *all* test graphs is therefore exact. E truncates it to
finitely many coordinates and uses ℓ2.
*Proof:* the inequality ≤ is s(T,G)s(G,H) ≤ s(T,H), and T = G gives equality.

**T1 (balls are up-cones).** If G ↛ H then d(G,H) ≥ ρ(G,H) ≥ |G,H|/e(G) ≥ 1/e(G).
So B(G, 1/e(G)) ⊆ ↑G = {H : G → H}. Consequences:
- every up-set ↑G is open;
- if H_k → G in d, then G → H_k for all large k;
- no core is a limit of cores below it or incomparable to it: cores are approached only
  from above. In particular "metric density inside order intervals" fails near the top
  endpoint: if G < K < H then d(K,H) ≥ 1/e(H).

**T2 (the point K_∞ and the reduction to bounded ω).** For n ≥ χ(G),
d(K_n, G) = 1 − t(n, ω(G))/C(n,2), using the paper's clique theorem. So (K_n) is Cauchy, and its
limit K_∞ in the completion satisfies **d(K_∞, G) = 1/ω(G)**.
Hence the ball of radius ε around K_∞ contains every graph with ω > 1/ε, and
**(Cores, d) is totally bounded iff, for every R, the cores with ω ≤ R are.**
The whole compactness question lives inside K_{R+1}-free graphs, starting with
triangle-free ones. T8 below settles it: already the triangle-free cores are not totally bounded.

**T3 (rotated floor map; right-continuity of the circular line).** For r/s ≤ p/q (lowest terms),

  ρ(K_{p/q}, K_{r/s}) ≤ s − rq/p.

*Proof:* take f_c(i) = ⌊(i+c) r/p⌋ with c uniform in Z_p. An edge at distance δ is broken
iff its image difference D ∈ {⌊δr/p⌋, ⌈δr/p⌉} is < s, or by symmetry > r − s. These two
cases cannot both occur, because r/s ≥ 2. The probability of D = ⌈δr/p⌉ is
(δr mod p)/p exactly, so the break probability is max(0, s − δr/p) ≤ s − qr/p.
Checked exactly by `check_bound.py`: on all 15,126 pairs with p ≤ 39 the worst edge's break
probability is exactly min(1, s − rq/p).
Consequences:
- t ↦ K_t is **right-continuous** at every rational t ≥ 2:
  d(K_x, K_t) ≤ s_t(1 − t/x) → 0 as x ↓ t;
- every circular clique, including every K_n (n ≥ 2) and every odd cycle, is an
  accumulation point of strictly larger cores.

**T4 (source-side Farey staircase).** Let G have n vertices. For every weighting w,
x ↦ |G, K_x|_w is constant on [a/b, c/d) whenever a/b < c/d are consecutive among the
fractions ≥ 2 with numerator ≤ n.
*Proof:* G − S → K_x iff χ_c(G − S) ≤ x, and χ_c(G − S) has numerator ≤ n (Vince), so
χ_c(G − S) ≤ x < c/d forces χ_c(G − S) ≤ a/b.
So x ↦ s(G, K_x) is a step function. This generalizes EFJT Cor. 3.2 and the constancy
statements in their paper.
For G = K_c, c = p/q, the step just below c starts at the **left Farey parent** c_L, because
fractions strictly between Farey neighbours have larger numerator. Hence

  d(K_x, K_c) = J(c) := ρ(K_c, K_{c_L}) for every x ∈ [c_L, c), with 1/e(K_c) ≤ J(c) ≤ 1/p,

where the upper bound is T3 with s_L p − r_L q = 1. So the circular line has a **left jump of exactly J(c)
at every rational c**. Computed: J(3) = 1/3, J(5/2) = 1/5, J(8/3) = 3/28, J(4) = 1/6.

**T6 (the irrationals inside the completion).** Let α > 2 be irrational, with continued-fraction
convergents c_k = p_k/q_k. Then (K_{c_k}) is Cauchy, with

  d(K_{c_k}, K_{c_{k+1}}) ≤ 1/(q_k · max(c_k, c_{k+1})) ≤ 1/(2 q_k).

*Proof of the bound:* consecutive convergents satisfy |c_{k+1} − c_k| = 1/(q_k q_{k+1}). Apply T3 with the
smaller one as target; its denominator is ≤ q_{k+1}. The q_k grow at least like Fibonacci numbers, so
the bounds are summable.

Write K_α for the limit. Then:
1. **K_α is a new point.** It is not the class of any finite graph. Suppose d(K_α, G) = 0. By T1,
   G → K_{c_k} for all large k, so χ_c(G) ≤ α, and χ_c(G) < α because α is irrational. Fix a rational
   z ∈ (χ_c(G), α). Then K_z → K_{c_k} for large k, while K_z ↛ G, so
   d(K_{c_k}, G) ≥ ρ(K_z, G) ≥ 1/e(K_z) > 0. This contradicts d(K_α, G) = 0.
2. **α ↦ K_α is injective.** For α < β pick a rational z ∈ (α, β). The same argument gives
   d(K_α, K_β) ≥ 1/e(K_z).
3. **α ↦ K_α is continuous on the irrationals.** If α and β share their first n partial quotients, they
   share their convergents up to c_{n−1}, so d(K_α, K_β) ≤ Σ_{k ≥ n−1} 1/q_k → 0.

So the completion contains a continuous injective image of the irrationals of (2, ∞), and is uncountable.
Each rational c is approached from the right by K_x, x ↓ c (T3). Approaching it from the left is
exactly the C1 question. Under C1, the sequence (3k−1)/k ↑ 3 has no Cauchy subsequence: any subsequence
has a further subsequence whose indices at least double at each step, and that one is ε-separated.

## The completion is not compact

**T7 (spectral Motzkin–Straus bound).** Let G be d-regular on N vertices with all nontrivial
adjacency eigenvalues of absolute value ≤ λ. Then for every graph H on k vertices

  s(G,H) ≤ 1 − 1/ω(H) + λk/d.

*Proof:*
1. A map f: V(G) → V(H) partitions V(G) into parts A_t with |A_t| = p_t N.
2. The kept edges number Σ_{tu∈E(H)} e(A_t, A_u). By the expander mixing lemma,
   e(A_t, A_u) ≤ dN·p_t p_u + λN·√(p_t p_u).
3. Divide by e(G) = dN/2. By Motzkin–Straus, 2Σ_{tu∈E(H)} p_t p_u ≤ 1 − 1/ω(H).
4. By Cauchy–Schwarz, Σ_{tu∈E(H)} √(p_t p_u) ≤ (Σ_t √p_t)²/2 ≤ k/2.
5. So the unit weighting already keeps at most the stated fraction, and s is at most the kept
   fraction under any single weighting.

So high-degree expanders look like K_∞ from the source side: s(G_d, H) → 1 − 1/ω(H) = s(K_∞, H).

**T8 (an infinite, asymptotically maximal, equilateral family).** Choose d_m-regular graphs G_m
(m = 1, 2, …) such that:
- λ(G_m) ≤ 2√(d_m − 1), i.e. Ramanujan, which also makes them non-bipartite;
- G_m has odd girth > max_{l<m} |V(G_l)| (in particular it is triangle-free);
- d_m ≥ (|V(G_l)|·√d_l)² for all l < m.

Such graphs exist. Two sources:
- LPS graphs X^{p,q} with Legendre symbol (p/q) = 1: these are non-bipartite and Ramanujan, and their
  girth → ∞ as q → ∞ for fixed p.
- Random d-regular graphs: Friedman's theorem holds with high probability, and having no cycle of
  length ≤ g has probability bounded away from 0.

Then for l < m:
- s(G_m, G_l) ≤ ½ + 2|V(G_l)|/√d_m ≤ ½ + 2/√d_l, by T7 with ω(G_l) = 2;
- s(G_l, G_m) = s(G_l, K₂) ≤ ½ + 4/√d_l. Under any map, the kept subgraph of G_l maps into G_m. If it
  contained an odd cycle, its image would contain an odd cycle of length ≤ |V(G_l)|, which is
  impossible. So the kept subgraph is bipartite. Then apply T7 with H = K₂.

Hence **d(G_l, G_m) ≥ 1 − (½ + 4/√d_l)² ≥ 3/4 − 8/√d_l**.

Consequences:
- **(Cores, d) is not totally bounded and its completion is not compact.** This holds even inside the
  triangle-free cores, which by T2 is the critical case.
- **For graphs with an edge, sup d = 3/4 and it is not attained.** Every s(G,H) ≥ s(G,K₂) > ½ when G
  and H have an edge. The value s(G,K₂) is a minimum over a compact set of weightings of max-cut
  fractions, each of which is > ½. So d < 3/4 always, and T8 shows 3/4 is the supremum. The family
  (G_m) is asymptotically equilateral at this maximal distance.

Literature check, Nov 2026. I searched the full texts of FJT arXiv 0802.0423, Färnqvist's thesis
(LiU Diss. 1496, Ch. 6) and EFJT arXiv 0904.4600. None of them contains any statement on completeness,
completion, compactness, limit points or diameter of (G≡, d); the thesis's Lemma 6.25 only proves
that d is a metric. None has a spectral or expander bound on s. The thesis's random-graph result
(Prop. 6.33) concerns G(n,p) as the target, via ω. So T6–T8 appear to be new. The DMTCS 2015
version was not read separately.

## Not locally compact; finite tests are blind

**T9 (no compact neighbourhood of K_∞).** Fix n ≥ 2 and take G_m as in T8, with in addition
d_m ≥ (4n(|V(G_l)|+n))² for l < m. Then:
- d(K_∞, G_m ⊔ K_n) = 1/n, by T2;
- d(G_l⊔K_n, G_m⊔K_n) ≥ 1 − s(G_m, G_l⊔K_n) ≥ 1/(2n), by T7, since the target has clique number n.

**T10 (no compact neighbourhood of K₂).** Let L be odd and S_L(X) be X with every edge subdivided into
L edges. Take G_m Ramanujan with odd girth > 3L and d_m ≥ (8|V(G_l)|)² for l < m. Then:
- ρ(S_L(G_m), K₂) ≤ 1/(2L). Colour at random, and break one random edge of each path whose ends got
  the same colour.
- ρ(S_L(G_m), S_L(G_l)) ≥ 1/(4L). Let h be the bounce homomorphism S_L(Y) → Y. Under h, unbroken paths
  become odd walks of length ≤ L. So the unbroken G_m-edges map into the triangle-free, loopless graph
  O on V(G_l) of "odd walk of length ≤ L". By T7 at most ¾ of the paths are unbroken.

So every ball around K₂ contains an infinite separated family.

**T11 (no compact neighbourhood of any vertex-transitive core).** Let G be a vertex-transitive core
with degree r, clique number ω and diameter D, and let L ≥ 2D.

The construction:
- The *copier* is G plus a twin z′ of a vertex z. In a core no neighbourhood contains another, so
  every map to G sends z′ to the image of z.
- The *chain* Γ is L copiers glued twin-to-vertex, followed by one edge to the second terminal.
  Every map of Γ to G sends the two terminals to an edge of G.
- S(X) replaces each edge of X by Γ.

The estimates:
- ρ(S(X), G) ≤ 1/L: map X at random, and repair each violated chain at one random copier.
- ρ(S(G_m), S(G_l)) ≥ 1/(2ω(L(|E(G)|+r)+1)), with G_l Ramanujan of girth ≥ 20. Unbroken chains map
  terminals into the "Γ-reachability" graph W, which is loopless with ω(W) ≤ ω, because bounded
  regions lie in S(tree) → G. Then T7 applies.

This covers K_n, odd cycles, all circular cliques, Kneser graphs and Petersen. T10 is the case G = K₂,
where Γ is an odd path. Open: rigid cores (no automorphisms) and the points K_α.

**Profiles (paper Prop. `prop:profiles`).**
- T0, the Yoneda identity: q(G,H) = max_T [q(T,H) − q(T,G)].
- If G has odd girth > k, then |T,G|_w = |T,K₂|_w for every T on ≤ k vertices and every weighting w.
  The kept subgraph has no short odd cycle, so it is bipartite.
- Hence finitely many tests cannot determine d. The T8 graphs of large girth all have the profile of
  K₂, yet they are pairwise ≈ 3/4 apart and ≈ 1/2 away from K₂. This is the d-level version of the
  "blind to χ" result in `euclidean_metric/`.

**Paper.** Everything above is now in `Paper/paper.tex`, in the section "The Topology of the Ratio
Metric" (`sec:topology`, Theorems 6.1–6.11, Proposition 6.12, Conjecture 6.13). It also adds a Lean table row, open questions, abstract
sentences and bibliography entries.
`topology_section.tex` here is the earlier standalone draft.

## Computed (`exp_circ.py`, `exp_cauchy.py`, `sep3.py`, `ratio.py`)

Along x_k = (3k−1)/k ↑ 3, write d(i,j) = d(K_{x_j}, K_{x_i}) for i < j:

| (i,j) | (1,2) | (1,3) | (2,3) | (1,4) | (2,4) | (3,4) | (1,5) | (2,5) | (3,5) | (4,5) |
|---|---|---|---|---|---|---|---|---|---|---|
| d | 1/5 | 1/5 | 3/28 | 5/22 | 3/22 | 5/66 | 5/21 | 15/98 | 8/77 | 1/17 |

**The doubling sequence d(i,2i)**, all values exact:

| i | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| d(i,2i) | 1/5 | 3/22 | 27/221 | 112/989 | 259/2411 | ∈ [0.0928, 0.10307] (both rigorous; see `further/exact_6_rerun.txt`) |
| ≈ | 0.2000 | 0.1364 | 0.1222 | 0.1132 | 0.1074 | 0.093–0.103 |
| T3 bound i/(6i−1) | 0.200 | 0.182 | 0.176 | 0.174 | 0.172 | 0.171 |

A background job (`sh -c 'for i in 6 7 8 9 10 12; do python3 sep3.py $i …'`) writes the certified
values to `exact_<i>.txt`. Every value i ≤ 5 is proved optimal: the B&B shows that no map loses less
than the LP value at the optimal weights.

The denominators are multiples of P = 6i−1. The successive differences are 0.0142, 0.0090, 0.0058 and
≈ 0.0039 (the last from the i = 6 upper bound), each about 0.64–0.67 of the previous one. That fits a geometric or ~1/i tail with limit ≈ 0.09–0.10. It fits
log-decay poorly: log-decay would need the ratios to be 0.71 and then 0.78.

**Large ratios** (j ≫ i) grow towards ρ(K3, ·)-type values:
- d(1,j) for j = 2, 4, 8, 12, 16: 0.200, 0.227, 0.253, 0.264, 0.271;
- d(2,4) = 0.136, d(2,8) = 0.179.

**What the optimal mixtures look like** (`structure.py`, i = 3, 4). There are three kinds of maps:
- the monotone floor map, steps `0+0+…`, which breaks i edges of class Q and nothing else;
- "degree-2" maps, mostly `+` steps, which break only long classes;
- intermediate maps that trade class-Q breaks for class-(Q+1) breaks.

The dual weight sits about 65% on class Q, about 16% on Q+1, with a tail on the rest.

**A refuted shortcut.** "Every map breaks ≥ i edges of classes Q ∪ (Q+1)" would have given ρ ≥ 1/12 and
proved C1. It is false from i = 4: some maps break no edge of those two classes. With uniform weights on
classes Q..Q+m, the minimum number of breaks is 0 for small m and exactly i once m ≥ m₀(i), and
m₀ grows: m₀ = 2 at i = 4, 5, and m₀ ∈ {3, 4} at i = 6. So a certificate for C1 has to spread weight over
a growing number of classes.

## Conjectures

**C1 (non-compactness).** inf over i of d(K_{x_{2i}}, K_{x_i}) > 0, for x_k = (3k−1)/k. Evidence: the
exact table above, which extrapolates to about 0.09. Since ρ is increasing in the source and decreasing
in the target, d(i,j) ≥ d(i,2i) for all j ≥ 2i, so C1 needs only this one sequence. If C1 holds, then
{K_{x_{2^m}}} is an infinite ε-separated family of triangle-free cores, so (Cores, d)
is not totally bounded. T8 already proves that with expanders. C1 is the finer statement that
non-compactness already happens inside the closure of the circular line. Neighbouring pairs (j = i+1) do converge (≤ 1/(3j−1)), so the
non-compactness would come from scale, not from neighbouring pairs.

## T5: every graph with an edge is a limit point, approached from above

**T5.** Let G have an edge, and let a/b = ω_c(G) = max{x : K_x → G} be its circular clique number.
For rational x > a/b put H_x = G ⊔ K_x. Then:
- G → H_x and H_x ↛ G, and H_x → H_{x'} iff x ≤ x', so the classes are distinct and strictly above G;
- d(G, H_x) = ρ(K_x, G) ≤ ρ(K_x, K_{a/b}) ≤ b(1 − a/(bx)) → 0 as x ↓ a/b.

*Proof:*
- d(G,H_x) = ρ(H_x, G), because G → H_x.
- ρ of a disjoint union is the max of the ρ's, since |·|_w is additive over components.
- ρ(K_x, G) ≤ ρ(K_x, K_{a/b}), because K_{a/b} → G.
- The last inequality is T3.

Together with T1: **the space has no isolated points except K1, and every point is approached
only from above** in the homomorphism order.

Caveat: this uses that the circular clique number is attained, i.e. a maximum. I believe this is
standard, since the circular-colouring literature defines ω_c as a max, but I have not located or
checked a proof. Without it, the argument still works when
sup{x : K_x → G} is irrational, by Dirichlet approximation from below.
