# Deletion ratios: how much does a larger target help?

Dec 23 2026. In the paper: Section 3, "Linear Inequalities between Targets". Graphs are finite and simple. For H → K put

> **κ(H,K) = sup { |G,K| / |G,H| : G with |G,H| > 0 }**,

the best constant in |G,K| ≤ κ·|G,H| for all G. Since H → K, κ ≤ 1. (If H ↛ K then G = H shows that no constant works.)
The ratio metric of Färnqvist–Jonsson–Thapper compares *kept* edges. It is trivial when H → K; κ is the missing information there.

**Summary**

| | Statement |
|---|---|
| R1 | Exact minimax formula for κ(H,K) on the Hom complex; Motzkin–Straus is the case H = K₁ |
| R2 | κ(H,K) ≥ ν(H)/ν(K) for ν = ω, the Lovász number ϑ̄, and χ_f (false for ν = χ) |
| R3 | s·κ(H,K_s) → χ_f(H); for vertex-transitive H, κ(H,K_s) = χ_f(H)/s iff H has a b-fold s-colouring with s/b = χ_f(H) |
| R4 | κ(H, H∨⋯∨H) = 1/q for the join of q copies, for **every** H |
| R5 | Dichotomy: κ < 1 iff every one-edge extension of H maps to K |
| R6 | κ(K_r,K) and κ(C_{2k+1},K₃) in closed form |
| R7 | log(1/κ) satisfies the *reverse* triangle inequality: the homomorphism order is a discrete spacetime |
| R8 | Every finite non-empty set of integers ≥ 0 is { \|G,H\| : ω(H) = r } for some connected G (r ≥ 2). Answers an open question of the paper |
| R9 | **All** linear inequalities among \|G,H₁\|,…,\|G,H_m\|, for any finite list of targets: each is equivalent to the existence of a mixed strategy on Hom(∏H_i,K) |
| R10 | (r+1)\|G,K_r\| ≤ (r−1)\|G,K_{r−1}\| + 2\|G,K_{r+1}\|, best possible. So r ↦ \|G,K_r\| is convex at r = 2, 3, but **not** at any r ≥ 4 |
| R11 | \|G,H\| ≥ b·\|K_{χ(G)},K_s\| if H has a b-fold s-colouring; so \|G,H\| ≥ (1−o(1)) χ(G)²/(2χ_f(H)) for every target H |

## R1. The minimax formula
A *point* of |Hom(H,K)| is a family μ = (μ_x), x ∈ V(H), of probability measures on V(K) such that for xy ∈ E(H) every
vertex of supp μ_x is adjacent to every vertex of supp μ_y. (The supports are the cells of Lovász's Hom complex.) Let
fail_μ(x,y) = Pr[u ≁ v] for independent u ~ μ_x, v ~ μ_y, where u = v counts as non-adjacent. So fail_μ(x,y) = 0 if xy ∈ E(H).

**Theorem R1.** For H → K,  κ(H,K) = min_m max_{x,y ∈ V(H)} E_{μ~m}[ fail_μ(x,y) ],
over probability measures m on |Hom(H,K)|; x = y is allowed. Finitely supported m suffice.

*Upper bound.* Let h: G−S → H with |S| = |G,H|. Draw μ ~ m, then φ(v) ~ μ_{h(v)} independently for v ∈ V(G). An edge of G−S
is mapped to an edge of K with certainty. An edge uv of S fails with probability at most max_{x,y} E fail_μ(x,y). So the expected
number of failures is at most that maximum times |S|, and some φ does at least as well as the average.

*Lower bound.* Let c be the right side. |Hom(H,K)| is compact, fail is continuous and there are finitely many pairs, so by the
minimax theorem there are weights w ≥ 0 on the pairs {x,y} with xy ∉ E(H) (x = y allowed), of sum 1, with Σ w_xy fail_μ(x,y) ≥ c for every
point μ. Fix ε > 0. Replace each x by an independent set B_x of n vertices, with B_x complete to B_y when xy ∈ E(H). Add a set S of
edges: for each pair with xy ∉ E(H), a random graph between B_x and B_y (inside B_x if x = y) with ε w_xy n² expected edges. With high probability
|S| = (1+o(1)) ε n², and for all subsets A ⊆ B_x, A' ⊆ B_y the number of S-edges between A and A' is within o(n²) of its expectation
(Chernoff and a union bound over 4ⁿ pairs). Call the graph G. Then |G,H| ≤ |S|. Let φ: V(G) → V(K) be optimal and let μ_x be the image under φ of
the uniform measure on B_x. Since |G,K| ≤ |G,H| ≤ |S|, fail_μ(x,y) ≤ (1+o(1))ε for xy ∈ E(H), and the failures in S number
ε n² Σ w_xy fail_μ(x,y) − o(n²). So |G,K|/|G,H| ≥ c_ε − o(1), where c_ε is the minimum of Σ w fail_μ over all families with
fail_μ ≤ 2ε on E(H). By compactness c_ε → c as ε → 0. ∎

**Motzkin–Straus.** For H = K₁ this says sup |G,K|/e(G) = min_μ fail_μ = 1/ω(K).

## R2. Three obstructions
**Theorem R2.** If H → K then κ(H,K) ≥ max( ω(H)/ω(K), ϑ̄(H)/ϑ̄(K), χ_f(H)/χ_f(K) ).

*ω.* κ is submultiplicative, κ(H,L) ≤ κ(H,K)κ(K,L), by its definition. Hence 1/ω(K) = κ(K₁,K) ≤ κ(K₁,H)κ(H,K) = κ(H,K)/ω(H).

*ϑ̄.* Let k = ϑ̄(K). There is a symmetric M on V(K) with M ≽ J/k, M_uu = 1 and M_uv = 0 for uv ∈ E(K); so M ≤ 1 entrywise. Dually there is
B ≽ 0 on V(H) with trace 1, B_xy = 0 for distinct non-adjacent x, y, and ⟨B,J⟩ = ϑ̄(H). For a point μ put N_xy = μ_xᵀMμ_y. Then
N ≽ J/k, so ⟨B,N⟩ ≥ ϑ̄(H)/k. But N_xy = 0 on edges and B_xy = 0 on non-edges, so
⟨B,N⟩ = Σ_x B_xx N_xx ≤ Σ_x B_xx fail_μ(x,x). So under every m, some x has E fail_μ(x,x) ≥ ϑ̄(H)/ϑ̄(K).

*χ_f.* Let J be a random independent set of K with Pr[u ∈ J] = p = 1/χ_f(K) for every u. As 1[u ≁ v] ≥ Pr[u,v ∈ J]/p,
fail_μ(x,x) ≥ E_J μ_x(J)²/p. Let w be an optimal fractional clique of H: Σw = χ_f(H), and w(I) ≤ 1 for independent I. For each J the set
I_J = {x : μ_x(J) > 0} is independent in H. By Cauchy–Schwarz
(p χ_f(H))² = (E_J Σ_x w_x μ_x(J))² ≤ E_J w(I_J) · E_J Σ_x w_x μ_x(J)² ≤ p Σ_x w_x fail_μ(x,x).
So the w-average of fail_μ(x,x) is at least p χ_f(H). ∎

The chromatic number does not obey this: κ(C₅,K₅) = 1/2 < 3/5 by R3. Alipour and Gohari ("Relative fractional independence number", arXiv 2307.06155)
study a similar relative parameter, the maximum over W of α(G⊠W)/α(H⊠W). We do not know how the two are related.

## R3. Fractional chromatic number as a deletion rate
**Theorem R3.** (a) κ(H,K_s) ≥ χ_f(H)/s for all s ≥ χ(H), and s·κ(H,K_s) → χ_f(H).
(b) If H has a b-fold colouring with s colours and s/b = χ_f(H), then κ(H,K_s) = χ_f(H)/s.
(c) The converse of (b) holds if H has an optimal fractional clique with all weights positive, in particular if H is vertex-transitive.

*Proof.* The bound in (a) is R2. (b) Let x get the set F(x) of b colours and μ_x be uniform on F(x). Adjacent vertices have disjoint sets, so this is a point, and
fail(x,y) = |F(x)∩F(y)|/b² ≤ 1/b. For the limit, take a, b with a/b = χ_f(H) and H → K_{a:b}. For s ≥ a and j = ⌊s/a⌋, κ(H,K_s) ≤ κ(H,K_{ja}) = χ_f(H)/(ja).
(c) For K = K_s the proof of R2 reads χ_f(H)² = (Σ_c Σ_{x∈I_c} w_x μ_x(c))² ≤ (Σ_c w(I_c)) (Σ_c Σ_x w_x μ_x(c)²) ≤ s Σ_x w_x fail_μ(x,x), where
I_c = {x : μ_x(c) > 0}. If κ = χ_f(H)/s, equality holds for almost every μ of an optimal m. Then μ_x(c) is a constant λ whenever it is positive, and w(I_c) = 1 for all c. So
χ_f(H) = λs, every μ_x is uniform on b = 1/λ = s/χ_f(H) colours, and adjacent vertices have disjoint colour sets. ∎

Example: |G,K₅| ≤ ½|G,C₅| for every G, and ½ is best possible. κ(C₅,K_s) = 5/(2s) exactly when 5 | s.

## R4. Joins
**Theorem R4.** If H → K₁ and H → K₂ then 1/κ(H,K₁∨K₂) ≥ 1/κ(H,K₁) + 1/κ(H,K₂) (here K₁, K₂ are any graphs). For the join H^{∨q} of q copies of H, κ(H,H^{∨q}) = 1/q.

*Proof.* Take independent optimal strategies m₁, m₂ and use p μ¹ + (1−p) μ². It fails with probability at most p²κ₁ + (1−p)²κ₂; the choice p = κ₂/(κ₁+κ₂) gives
κ₁κ₂/(κ₁+κ₂). By induction κ(H,H^{∨q}) ≤ 1/q, and R2 for ω gives ≥ 1/q. ∎

So 1/κ(H,·) behaves like a clique number relative to H: it is ω for H = K₁, monotone, and superadditive under joins.

## R5. When is there a uniform gain?
For x, y with xy ∉ E(H), x = y allowed, let H_xy be H with a new twin x' of x and a new twin y' of y, and the edge x'y'.

**Theorem R5.** For H → K the following are equivalent. (i) κ(H,K) < 1. (ii) H_xy → K for all such x, y. (iii) |G,H| ≤ 1 implies G → K. (iv) |G,K| < |G,H| whenever |G,H| > 0.
If they hold, κ(H,K) ≤ 1 − 1/(2|V(H)| + n̄), where n̄ is the number of non-adjacent pairs of distinct vertices. They imply ω(K) > ω(H).

*Proof.* (ii)⇒(i): for x ≠ y restrict H_xy → K to H, but use the images of x', y' for x and y; this is a point with fail(x,y) = 0. For x = y give x the uniform measure on the
images of the two adjacent twins; then fail(x,x) = 1/2. Mix these points with weights proportional to 1 and 2. (i)⇒(iv) is clear. (iv)⇒(iii): |G,K| < 1.
(iii)⇒(ii): deleting x'y' from H_xy leaves a graph that maps to H. The last claim is R2. ∎

So either some G has |G,H| = |G,K| = 1, or passing from H to K saves a fixed proportion of the deletions for *every* G.

## R6. Closed forms
**Cliques.** Let s = ω(K) ≥ r and s = qr + t with 0 ≤ t < r. Then κ(K_r,K) = ((r−t)/q + t/(q+1))/r. So κ(K_r,K) depends only on ω(K), and it is r/s if r | s.
*Proof.* The supports F_x are pairwise completely adjacent, so c_x = ω(K[F_x]) have sum at most s. By Motzkin–Straus fail(x,x) ≥ 1/c_x, and the mean of 1/c_x is least for balanced c_x.
Equality: split a K_s into r balanced parts and permute the parts at random. ∎  E.g. |G,K₃| ≤ ¾|G,K₂| and |G,K₄| ≤ ½|G,K₂|, both sharp.

**Odd cycles.** κ(C_{2k+1},K₃) = 3(k+1)/(2(2k+1)): the values are 1, 9/10, 6/7, … → 3/4.
*Proof.* A support in K₃ has at most 2 elements. Call x *double* if it has 2; its neighbours then have one common colour. Double vertices are pairwise non-adjacent. If there were k of them,
two adjacent vertices would be single, and following the cycle all single vertices would have the same colour, a contradiction. So there are at most k−1, each with fail(x,x) ≥ ½, and the mean of
fail(x,x) is at least 1 − (k−1)/(2(2k+1)), the claimed value. For equality use 3,{1,2},3,{1,2},…,3,1,2 with k−1 doubles and uniform measures, with a random rotation. For x ≠ y at a fixed distance j,
at most k−1 of the 2k+1 rotations put both on colour 3 (the k positions 0,2,…,2k−2 are not invariant under a non-zero rotation). In all other failing cases both lie among the other k+1 positions and fail with
probability at most ½. So the sum over rotations is at most (k−1) + (k+1)/2 < 3(k+1)/2. ∎

## R7. The homomorphism order as a spacetime
Put τ(H,K) = log(1/κ(H,K)) for H → K, and write H ≪ K if τ(H,K) > 0. Then:
- τ(H,L) ≥ τ(H,K) + τ(K,L) for H → K → L: the **reverse** triangle inequality. So if H → K ≪ L or H ≪ K → L then H ≪ L.
- By R5, H ≪ K iff every one-edge extension of H maps to K.
- τ(K₁,K) = log ω(K): the time elapsed since K₁ is the log of the clique number.
- log ω, log ϑ̄ and log χ_f are *steep* time functions: each grows by at least τ(H,K) from H to K. log χ is not.
- τ(K₁,K_r) + τ(K_r,K_{qr}) = τ(K₁,K_{qr}), so K₁ → K_r → K_{qr} is a maximal geodesic.

This is the algebraic part of the definition of a Lorentzian (pre-)length space (Kunzinger–Sämann); no topology is claimed. It complements the ratio *metric*, which measures pairs that are not
ordered.

## R8. Value sets are arbitrary
**Theorem R8.** Let r ≥ 2 and let A be a finite non-empty set of integers ≥ 0. There is a connected graph G with { |G,H| : ω(H) = r } = A. For r = 2, G can be a planar cactus of odd cycles.

*Proof.* Let A = {a₀ < … < a_l}, B_i = K_{r−2} ∨ C_{2i+3} for i ≥ 1, and glue at one vertex a₀ copies of K_{r+1} and a_i − a_{i−1} copies of B_i (1 ≤ i ≤ l), each B_i at a vertex of its cycle.
Let ω(H) = r. Then |K_{r+1},H| = 1. Also |B_i,H| ≤ 1, since B_i minus a cycle edge is r-colourable. B_j → B_i for j ≥ i, so |B_i,H| = 0 exactly for i ≥ i₀, for some i₀ depending on H. Blocks are edge-disjoint, so
|G,H| ≥ a₀ + Σ_{i<i₀}(a_i − a_{i−1}) = a_{min(i₀−1,l)}. For equality map B_{i₀} to H by f, map the B_j with j > i₀ through B_{i₀} fixing the glued vertex, delete one edge from every other block, and colour it with a K_r of H that contains the image
of the glued vertex; there is one because every cycle vertex of B_{i₀} lies in a K_r. (If i₀ > l use any K_r.) So |G,H| ∈ A.
Every value occurs: H = K_r gives i₀ = ∞ and a_l. For H = B_m, B_i → B_m iff i ≥ m, so a_{m−1} occurs for 1 ≤ m ≤ l. Indeed let i < m. The image of K_{r−2} is a clique Q of B_m, and the cycle of B_i maps into the common neighbourhood of Q. If Q
contains 1 or 2 cycle vertices, this neighbourhood is bipartite; otherwise Q = K_{r−2} and C_{2i+3} → C_{2m+3}, which is false. ∎

This answers the paper's question whether { |G,H| : ω(H) = r } is always an interval: no. Blow-ups also show it, since |G[t],H| = t²|G,H|: for C₅[t] and r = 2 the set is {0, t²}.

## R9. All linear inequalities between finitely many targets
Let H₁,…,H_m and K₁,…,K_l be graphs with at least one vertex, m ≥ 1, and α_i ≥ 0, β_j > 0. Let P = H₁×⋯×H_m (tensor product). For x, y ∈ V(P), x = y allowed, let
I(x,y) = {i : x_i y_i ∉ E(H_i)}; it is empty iff xy ∈ E(P).

**Theorem R9.** The following are equivalent.
(i) Σ_j β_j |G,K_j| ≤ Σ_i α_i |G,H_i| for every graph G.
(ii) P → K_j for each j, and there are probability measures m_j on |Hom(P,K_j)| with
Σ_j β_j E_{m_j} fail(x,y) ≤ Σ_{i∈I(x,y)} α_i for all x, y ∈ V(P).

*Proof.* (ii)⇒(i). Let h_i: G−S_i → H_i be optimal and h = (h_1,…,h_m). For each j draw μ ~ m_j and φ_j(v) ~ μ_{h(v)} independently. An edge uv fails with β-weighted expectation at most
Σ_{i∈I(h(u),h(v))} α_i, and i ∈ I(h(u),h(v)) forces uv ∈ S_i. Sum over the edges.
(i)⇒(ii). If P ↛ K_j, then G = P has |P,H_i| = 0 for all i and |P,K_j| > 0. So let P → K_j for all j, and suppose no such measures exist. By the minimax theorem (the strategies for different j are
chosen separately and their payoffs add) there are weights w ≥ 0 on the pairs with I(x,y) ≠ ∅, of sum 1, and δ > 0 with Σ w_xy (Σ_j β_j fail_{μ^j}(x,y) − Σ_{i∈I(x,y)} α_i) ≥ δ for all points μ^j. Build G from P and w as
in R1. Projecting to H_i shows |G,H_i| ≤ (1+o(1)) ε n² Σ_{xy: i∈I(x,y)} w_xy. Since P → K_j, |G,K_j| ≤ |S|, so the compactness argument of R1 applies to each j. Hence
Σβ_j|G,K_j| − Σα_i|G,H_i| ≥ ε n² (δ − o(1)) > 0 for small ε and large n. ∎

Every linear inequality with constant coefficients has this form after moving terms (with no H_i there is none). The vectors (|G,H₁|,…,|G,H_m|) are closed under addition, by disjoint unions, so the closure of their positive multiples is a
convex cone, and R9 describes its dual. **Corollary.** |G,K| can be bounded by a function of |G,H₁|,…,|G,H_m| iff H₁×⋯×H_m → K, and then |G,K| ≤ Σ|G,H_i|. R1 is the case m = l = 1.

## R10. Is r ↦ |G,K_r| convex?
**Theorem R10.** (a) For 1 ≤ a < r < b and every G, with θ = C(a+b−r,2)/C(b,2),
|G,K_r| ≤ θ|G,K_a| + (1−θ)|G,K_b|.
(b) In particular |G,K_r| ≤ (r−1)/(r+1)·|G,K_{r−1}| + 2/(r+1)·|G,K_{r+1}| for r ≥ 2. So |G,K₁|, |G,K₂|, |G,K₃|, |G,K₄| is a convex sequence for every G.
(c) In (b) the coefficient (r−1)/(r+1) cannot be lowered, whatever the other coefficient is. So for every r ≥ 4 there is G with |G,K_r| > ½(|G,K_{r−1}| + |G,K_{r+1}|).

*Proof.* (a) Let f: G−S → K_a and g: G−T → K_b be optimal, and D a random set of r−a colours of g. Colour v by g(v) if g(v) ∈ D and by f(v) otherwise (disjoint palettes), using r colours. An edge in S∖T can fail only if both g-colours, which differ, avoid D:
probability θ. An edge in T∖S can fail only if its common g-colour is in D: probability (r−a)/b ≤ 1−θ, since 1−θ is the probability that D meets a given pair. An edge in S∩T fails with probability at most 1 = θ + (1−θ).
(b) a = r−1, b = r+1; for r = 2, |G,K₂| ≤ ⅓e + ⅔|G,K₃| together with |G,K₂| ≤ ½e gives ½e + ½|G,K₃|, and for r = 3 the weights are ½, ½.
(c) Take K_{r−1}×K_{r+1} with classes (x,y), blow each up to t vertices, keep one distinguished vertex per class, and add the edges between distinguished vertices of (x,y) and (x,y') for all x and y ≠ y'; use sparse quasi-random light edges
as in R1 instead of single edges. Then |G,K_{r+1}| = 0 and |G,K_{r−1}| ≤ |S|. In a point of |Hom(K_{r−1}×K_{r+1},K_r)| the classes using a given colour pairwise share a coordinate. Seen as edges of the complete bipartite graph K_{r−1,r+1} they pairwise meet, so they lie in a star. The r centres form a
vertex cover, so they contain the whole side of size r−1. If the last centre is y₀ on the other side, all pairs (x,y),(x,y') with y, y' ≠ y₀ fail: a fraction (r−1)/(r+1). If it repeats some x₀, all pairs with x ≠ x₀ fail, and at least (b/2−1)/(b−1) of those with
x = x₀, where b = r+1; for b ≥ 4 this is again at least (r−1)/(r+1) in total. So |G,K_r| ≥ ((r−1)/(r+1) − o(1))|S|, and (r−1)/(r+1) > ½ for r ≥ 4. ∎

*Explicit example for r = 4* (`convex.py`): with single light edges (30 of them) and t ≥ 150, |G,K₃| = 30, |G,K₄| = 18, |G,K₅| = 0, and 18 > 15. None of the 1276 cores with n ≤ 9 violates convexity, so small cases are misleading here.

In terms of maximum r-cuts: mc₁, mc₂, mc₃, mc₄ is always concave, and concavity can fail from r = 4 on.

## R11. A chromatic lower bound for every target
**Theorem R11.** If H has a b-fold colouring with s colours (H → K_{s:b}), then |G,H| ≥ b·|K_{χ(G)},K_s| for every G. Hence for fixed H, |G,H| ≥ (1−o(1)) χ(G)²/(2χ_f(H)) as χ(G) → ∞.

*Proof.* As in R3(b), |G,K_s| ≤ |G,H|/b; this uses only fail ≤ 1/b. Next, |G,K_s| ≥ |K_{χ(G)},K_s|: let V₁,…,V_s be the classes of an optimal map and c_i = χ(G[V_i]). Then Σc_i ≥ χ(G), and a graph of chromatic number c_i has at least C(c_i,2) edges, so
|G,K_s| ≥ Σ_i C(c_i,2) ≥ |K_{χ(G)},K_s|. For the last claim take s/b = χ_f(H); |K_c,K_s| = c²/(2s) − O(c). ∎

For complete targets this is asymptotically sharp (G = K_n). In general let C(H) = limsup χ(G)²/(2|G,H|) as χ(G) → ∞. Then ω(H) ≤ C(H) ≤ χ_f(H); the lower bound comes from G = K_n. For C₅: 2 ≤ C(C₅) ≤ 5/2.

## Checks
- `kappa.py` computes κ by column generation over explicit mixed strategies. Its output is a true upper bound on κ up to rounding; it is exact if its local search found the optimum. It agrees with every closed form above.
- `verify.py` (log `verify.txt`): for all pairs H → K among the cores with n ≤ 6 and C₇, |G,K| ≤ κ|G,H| for all 1276 cores G with n ≤ 9, and κ < 1 iff all H_xy → K. It also builds seven graphs of R8 and finds exactly the prescribed values.
- Lean, `lean/NonHom/NonHom/DeletionRatio.lean`, no `sorry`: the upper bound of R1 for rational strategies (`nhf_mixed`), |G,H^{∨q}| ≤ |G,H|/q (`nhf_joinPow`), and the inequality of R2 for ϑ̄ after semidefinite duality (`theta_ratio`). The lower bound of R1, R3 and R5–R8 are not formalized.
- `convex.py` (log `convex.txt`): R10(a) for all 2 ≤ a < r < b ≤ 9 and R11 for C₅, C₇, Petersen, K₂–K₈ hold on all 1276 cores; the example of R10(c) is checked exhaustively. `multi.py` searches for strategies in R9; for (K₂,K₄) → K₃ it finds slack 0 at (½,½).
- Lean: `nhf_interpolate` is R10(b) for given deletion sets. R9, R10(c) and R11 are not formalized.
- Literature: R9–R11 were **not** searched for. For R1–R8, three web searches found no earlier source for κ. That is weak evidence of novelty; check the promise-CSP and Max-CSP literature before claiming it. The symmetrisation–minimax step is a standard method there.

## Open
1. Does κ(H,K) ≥ ν(H)/ν(K) hold for every ν in the asymptotic spectrum of graphs (Zuiddam)? R2 proves it for two of its points, ϑ̄ and χ_f.
2. For which non-clique K is κ(H,K) = max of the three bounds of R2?
3. Is κ(H,K) always rational? It is in every case computed.
4. What is C(H) in R11? In particular, is C(C₅) = 2?
5. How far from convex can r ↦ |G,K_r| be? By R10(b), |G,K_r| ≤ (r−1)/(r+1)·|G,K_{r−1}| + 2/(r+1)·|G,K_{r+1}|, but inequalities linking four or more consecutive terms are open. R9 makes each one a finite-dimensional problem.
