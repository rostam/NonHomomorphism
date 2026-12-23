# Toward exact formulas for |G,H| (Nov 28, 2026)

This follows `../omega_determined/` (Ω1–Ω3). In general no closed formula is possible: |G,K₂| is
max-cut, which is NP-hard, and under the Unique Games Conjecture the basic SDP is the best possible
polynomial-time approximation. So the aim is to find **families where an upper bound and a lower bound
meet**. The four directions below were all tried.

## 1. A general version of Ω1 (sandwich theorem)

**Theorem X1.** Let M be a graph and 𝒪 a set of *connected* graphs with X ↛ M for each X ∈ 𝒪. Let
𝒞 = {H : M → H and X ↛ H for all X ∈ 𝒪}. Then for every G,

  min_{H∈𝒞} |G,H| = e(G) − ex_→(G,𝒪),   max_{H∈𝒞} |G,H| = |G,M|,

where ex_→(G,𝒪) is the largest e(F) over subgraphs F ⊆ G such that no X ∈ 𝒪 maps into F.

*Proof.* M → H gives |G,H| ≤ |G,M|. A kept subgraph F maps to H, so no X ∈ 𝒪 maps to F. That gives
the lower bound. For the lower end take H = F ⊔ M with F extremal: a connected X maps to F ⊔ M only if it
maps to F or to M, so H ∈ 𝒞. The upper end is H = M. ∎

So |G,·| is constant on 𝒞 iff ex_→(G,𝒪) = max{e(F) : F ⊆ G, F → M}.

| Parameter of H | M | 𝒪 | Lower end | Upper end |
|---|---|---|---|---|
| ω(H) = r (Ω1) | K_r | {K_{r+1}} | e − ex(G,K_{r+1}) | \|G,K_r\| |
| odd girth 2k+1, k ≥ 2 | C_{2k+1} | {C_{2k−1}} | e − ex(G,{C₃,…,C_{2k−1}}) | \|G,C_{2k+1}\| |
| both | K_r and C_{2k+1} together | {K_{r+1}, C_{2k−1}} | … | … |

C_{2k−1} → F exactly when F has an odd cycle of length ≤ 2k−1, which explains the odd-girth row.

**Data** (`odd_girth.py`, connected graphs):

| n | graphs | 2-Turán (ω-class constant) | constant on odd girth 5 | constant on odd girth 7 |
|---|---|---|---|---|
| 5 | 21 | 20 | 21 | 21 |
| 6 | 112 | 108 | 112 | 112 |
| 7 | 853 | 800 | 853 | 853 |
| 8 | 11117 | 10163 | **11102** | 11117 |

- For odd girth 5 the class collapses far more often than for ω: 11102 of 11117 graphs at n = 8.
- For all those G, **|G,H| = τ_△(G)** (the minimum number of edges meeting every triangle) for *every* H
  with odd girth 5. Bipartite H give |G,K₂|.
- The 15 exceptions at n = 8 come from triangle-free graphs that do not map to C₅. The smallest have
  8 vertices, including two planar ones, `G?q`qg` and `GCQb`o` (`planar_clebsch.py`).
- The odd-girth-7 column is not informative for n ≤ 8, since there are too few vertices for an odd cycle
  of length ≥ 7 to matter.

**Corollary X2 (Brooks).** If r ≥ 3 and Δ(G) ≤ r, then G is r-Turán and
|G,H| = #(components of G isomorphic to K_{r+1}) for every H with ω(H) = r.

*Proof.* With Δ ≤ r, every K_{r+1} is a whole component. Delete one edge from each such component. By
Brooks' theorem the rest is r-colourable. ∎

Checked for r = 3, 4 on all connected graphs with n ≤ 8 (`brooks_check.py`).

## 2. Restricted dualities: one fixed target for a whole class

**Theorem X3.** Let 𝒦 be closed under subgraphs, and let D satisfy ω(D) = r, K_r → D, and
"every K_{r+1}-free graph in 𝒦 maps to D". Then for every G ∈ 𝒦,

  |G,D| = τ_{r+1}(G) = e − ex(G,K_{r+1}),

which is the lower end of the Ω1 range. That is, D is the "easiest" target with ω = r for all of 𝒦.

*Proof.* Take a minimum K_{r+1}-transversal and delete it. What remains is in 𝒦 and K_{r+1}-free, so it
maps to D. The lower bound is Ω1. ∎

- **Planar G, r = 2.** Naserasr (JCTB 2007) proved that every triangle-free planar graph maps to the
  Clebsch graph. So **|G, Clebsch| = τ_△(G) for every planar G.** C₅ does not have this property:
  the two planar 8-vertex graphs above give τ_△ = 0 but |G,C₅| ≥ 1. Sanity check: all 230 triangle-free
  planar graphs with n ≤ 8 map to Clebsch (`planar_clebsch.py`).
- **In general.** Nešetřil–Ossona de Mendez restricted dualities give such a D for every class of
  bounded expansion (planar, bounded degree, proper minor-closed) and every r. The same holds for odd
  girth via 𝒪 = {C_{2k−1}}.
- **Odd girth, planar.** The targets are projective cubes PC(2k). The case k = 2 is the Clebsch
  statement. For general k it is tied to a planar case of Seymour's edge-colouring conjecture; check its
  current status before relying on it.
- For Δ ≤ r, Corollary X2 is the special case D = K_r.

## 3. Real embeddings: the vector (SDP) relaxation

`sdp.py`, basic SDP: vectors x_{v,a} with Σ_a x_{v,a} = x₀, orthogonal within a vertex, and pairwise
inner products ≥ 0. It gives |G,H| ≥ ⌈e − SDP⌉.

**All small graphs:**

| n | K₂ exact | K₃ exact | C₅ exact |
|---|---|---|---|
| ≤ 5 | all | all | all |
| 6 | 111/112 | 112/112 | 105/112 |
| 7 | 849/853 | 853/853 | 648/853 (203 off by 1, 2 off by 2) |

**Named families** (`families.py`; lb = ⌈e − SDP⌉; ✓ means exact; ? means the MILP hit its time limit):

| G | n | e | K₂ | K₃ | C₅ | C₇ |
|---|---|---|---|---|---|---|
| Petersen | 10 | 15 | 3/3 ✓ | 0/0 ✓ | 2/2 ✓ | 2/3 |
| K(6,2) | 15 | 45 | 12/15 | 0/3 | 8/15 | 10/15 |
| K(7,2) | 21 | 105 | 32/35 | 7/15 | 24/35? | 28/35? |
| Möbius–Kantor | 16 | 24 | 0 ✓ | 0 ✓ | 0 ✓ | 0 ✓ |
| Dodecahedron | 20 | 30 | 4/6 | 0/0 ✓ | 2/3 | 3/6 |
| Grötzsch | 11 | 20 | 3/4 | 0/1 | 2/3 | 2/4 |
| Chvátal | 12 | 24 | 4/4 ✓ | 0/1 | 2/3 | 3/4 |
| Clebsch | 16 | 40 | 8/8 ✓ | 0/3 | 5/7 | 7/8 |
| L(K₅) | 10 | 30 | 10/10 ✓ | 4/5 | 8/10 | 9/10 |
| L(K₆) | 15 | 60 | 23/24 | 10/12 | 19/24 | 21/24 |
| C₇² | 7 | 14 | 4/4 ✓ | 1/1 ✓ | 3/4 | 3/4 |
| C₁₀² | 10 | 20 | 5/6 | 1/1 ✓ | 4/5 | 4/6 |
| C₁₁² | 11 | 22 | 5/6 | 1/2 | 4/6 | 5/6 |
| C₁₃³ | 13 | 39 | 12/13 | 4/5 | 10/13 | 11/13 |
| K₄×K₄ | 16 | 72 | 24/24 ✓ | 8/12 | 19/24 | 22/24 |

**What the embedding captures.**

- **K₂ on edge-transitive graphs.** Here the SDP value equals the eigenvalue bound e/2 + nλ_min/4. It
  is exact for Petersen (2.5 → 3), Clebsch (8), L(K₅) (10) and K₄×K₄ (24). These are closed formulas
  **|G,K₂| = ⌈e/2 + nλ_min/4⌉**, and they come from the real embedding of V(G) by the λ_min-eigenspace.
- **Clique, chromatic and topological obstructions are invisible to it.** The SDP gives 0 for
  |K(6,2),K₃| = 3 and |Clebsch,K₃| = 3, and 8 vs 12 for K₄×K₄. Those are exactly the cases the
  combinatorial theorems (Ω1–Ω3, X1–X3, Lovász-type arguments) handle.
- **So the two approaches complement each other.** Exact formulas come either from spectra (the SDP is
  tight) or from clique/girth sandwiches (Ω/X). Neither alone covers the paper's families.
- Embedding the *graphs* (rather than vertices) into a normed space via the metric d gives nothing more
  than the profile coordinates. The completion is not a length space, is totally disconnected, and is
  nowhere locally compact (`../metric_topology/further/`).

## 4. Turán gaps are unbounded, even for "genuine" graphs

The cones K₁ ∨ T over trees T are 2-connected and every edge lies in a triangle (`cone_gap.py`,
`cone_family.py`). For them:

  ex(K₁∨T, K₃) = e(T) + α(T),   mc₂(K₁∨T) = max_B (|B| + cut_T(B)),

and, writing gap = ex − mc₂, a short computation (using c(T−W) = 1 + Σ_{w∈W}(deg w − 1) − e(T[W])) gives

  **gap(T) = α(T) − 1 − max_{W ⊆ V} [ Σ_{w∈W} (deg w − 1) − 2e(T[W]) ].**

Both terms are tree DPs, so for cones over trees both ends of the Ω1 range are polynomial-time.

- **Upper bound.** Taking W = V ∖ I for a maximum independent set I gives
  gap(T) ≤ min_I e(T − I). This holds with equality for 897 of the 986 trees with n ≤ 12.
- **Cherry stars.** Let T_m be a centre with m+1 leaves and m pendant "cherries" (a vertex with two
  leaves). Then n(T_m) = 4m+2, and a case check per cherry gives **gap = m**. For the cone on 4m+3
  vertices, the |G,H| range over ω(H) = 2 is [m+1, 2m+1]. So the max/min ratio tends to 2.
- **Maximum gap.** Over all trees on n vertices it is ⌊(n−2)/4⌋ for every n ≤ 21 (exhaustive). The
  "gap exactly 1" observed on ≤ 8 vertices was a small-n effect; the smallest instance is T₁ = S(2,2).

**Theorem X4 (proved).** For every tree T on n ≥ 2 vertices, gap(K₁∨T) ≤ ⌊(n−2)/4⌋. This is sharp for
every n: take a cherry star T_m, then add j ≤ 3 extra leaves at its centre.

*Proof.* Root T and use the two exact DPs:
- A₀, A₁: the largest independent set with the root out / in.
- M₀, M₁: the largest value of |B| + cut(B) with the root out of / in B.

Then gap = (n−1) + max A − max M.

**Child summary.** Summarize a rooted subtree by
- A* = max(A₀,A₁) and c_s = max(M_s, M_{1−s} + 1);
- its **type** (δ, ε) = (A* − A₀, c₁ − c₀) ∈ {0,1} × {−1,0,1};
- its **potential** P = 4c₀ − 4A* − 3n.

**Recurrences.** For a root with children i, write X = Σc₀ᵢ, Y = ΣA*ᵢ, D = Σδᵢ, E = Σεᵢ. The DP
gives M₀ = X, M₁ = 1+X+E, A₀ = Y and A₁ = 1+Y−D. Hence:
- δ_r = [D = 0];
- ε_r = 1 + max(E,0) − max(0,2+E), which is −1, 0, +1 for E ≥ 0, E = −1, E ≤ −2;
- P_r = ΣPᵢ − 3 + 4max(0,2+E) − 4[D=0];
- 4(max M − max A) − 3n = ΣPᵢ − 3 + 4max(0,1+E) − 4[D=0].

**Invariant.** Every rooted tree satisfies P ≥ Λ(type), where

  Λ(0,−1)=5, Λ(0,0)=2, Λ(0,1)=−1, Λ(1,−1)=1, Λ(1,0)=2, Λ(1,1)=3.

The base case is a single vertex: type (1,−1) and P = 1.

**Induction step.** P_r is increasing in ΣPᵢ, so we may take Pᵢ = Λ(typeᵢ). Let a, b, c, p, q, d
count the children of types (0,−1), (0,0), (0,1), (1,−1), (1,0), (1,1). Then
E = −a + c − p + d and D = p+q+d. Using c = E + a + p − d, the children's total potential becomes

  ΣΛ = 4a + 2b + 2q + 4d − E =: Z − E,   with Z ≥ 0.

The six cases:
- D ≥ 1:
  - E ≥ 0: P_r − Λ_r = Z + 3E ≥ 0.
  - E = −1: P_r − Λ_r = Z ≥ 0.
  - E ≤ −2: P_r − Λ_r = Z − E − 2 + 4max(0,2+E) ≥ 0.
- D = 0 (so Z = 4a + 2b and E = c − a):
  - E ≥ 0: P_r − Λ_r = a + 2b + 3c > 0.
  - E = −1: P_r − Λ_r = 4a + 2b − 4 ≥ 0, since a ≥ 1.
  - E ≤ −2: a ≥ −E, so P_r − Λ_r ≥ 4a − E − 10 ≥ −5E − 10 ≥ 0.

**Conclusion at the root.** By the same substitution, 4(max M − max A) − 3n + 2 equals:
- D ≥ 1: Z + 3(E+1) when E ≥ −1, and Z − E − 1 when E ≤ −1;
- D = 0: a + 2b + 3c − 1 when E ≥ −1, and 4a + 2b + (a − c) − 5 when E ≤ −1, which is ≥ 0 because
  a − c ≥ 1.

All of these are ≥ 0. Hence 4·gap = 4(n−1) − 4(max M − max A) ≤ n − 2. ∎

`x4_proof.py` re-checks every case as an exact integer program. `x4_types.py` confirms that Λ is
attained, i.e. equals the true minimum of P for each type over all rooted trees with n ≤ 14.

**Sharpness, by hand.** For T_m every cherry contributes exactly 1 to the gap; for extra centre leaves
see `cone_family.py`.

## Open
1. Extend X4 to cones K_s ∨ T with r = s+1 (the smallest genuine non-3-Turán graph, K₂ ∨ C₅, is of this shape with a cycle), and to general bases F of bounded degeneracy.
2. Is the ratio (e − mc_r)/(e − ex) bounded for graphs in which every edge lies in a K_{r+1}?
3. A hybrid bound: the SDP with clique (Ω2) constraints added, i.e. a Lasserre level-2 or "SDP + Turán
   cuts" relaxation. Does it close the gaps for K(n,2), Clebsch→K₃ and K₄×K₄?
4. Explicit restricted-duality targets for K₄-free planar graphs, giving |G,D| = τ_{K₄}(G) for planar G.
