# Topological graph theory and |G,H| (2026-12-23)

Status: T1, T3, T4, T5 have proofs below (not refereed). **T2 is due to Gimbel–Thomassen.** Lean: only the zero-deletion winding obstruction
(`lean/NonHom/NonHom/Winding.lean`). Everything marked *data* is computation only.
Notation: G is a simple non-bipartite quadrangulation of the projective plane, w = |G,K₂|, W an odd cycle of G.
In such a G a cycle is contractible iff it is even. Examples: K₄, odd wheels, the Grötzsch graph, generalised Mycielskians of odd cycles.

## 0. Target K₂: duality (standard)
- G−S is bipartite iff S is dual to a one-sided closed curve set, so w is the length of a shortest one-sided cycle of the dual graph.
- On any surface, |G,K₂| is the least size of a set of edges in a fixed Z₂-class (all-ones cochain modulo cuts).
- Plane: this is a minimum T-join in the dual, T = odd faces. Hence polynomial (Hadlock, Orlova–Dorfman), and the odd-cycle LP is exact
  (Seymour; Guenin for graphs with no odd-K₅ minor). Dodecahedron: 12 odd faces, paired by adjacent faces, so 6; the SDP gives 4.

## 1. T1: winding lower bound
Let λ(H) be the least length of a closed non-backtracking (also cyclically) walk of even length in H.
**|G,H| ≥ min(w, λ(H)/2 − 2).** In particular λ(C_{2k+1}) = 4k+2 gives

    |G, C_{2k+1}| ≥ min(w, 2k−1),   with equality to w once 2k−1 ≥ w,

and |G,H| ≥ 1 for every H without 4-cycles.

*Proof.* Let G−S → H with |S| < w. Then G−S has a non-bipartite component K. K contains a one-sided cycle, so all its faces are open discs.
W² (W an odd cycle of K) is a product of conjugates of face boundaries in π₁. If every face walk were trivial in the free group π₁(H), then W² and
hence W would map to a trivial walk, which has even length: contradiction. So some face F of K has length ℓ ≥ λ(H).
Suppose F contains q faces, i edges and j vertices of G in its interior. Then q − i + j = 1 and ℓ = 4q − 2i = 4 + 2i − 4j.
Interior edges not in S lie in bipartite plane simple graphs on those j vertices, so there are at most 2j. Thus |S| ≥ i − 2j = (ℓ−4)/2. ∎
For 2k−1 ≥ w use C_{2k+1} ← K₂: |G,C_{2k+1}| ≤ w.

## 2. T2: G−e is 3-colourable iff e is not strictly inside a contractible 4-cycle
**Known:** Gimbel–Thomassen (1997): a projective graph whose contractible cycles have length ≥ 4 is 3-colourable iff it contains no non-bipartite
quadrangulation. A quadrangulation inside G−e has e inside one of its faces, which gives T2 at once. The facial case is stated in Simonyi–Tardos,
arXiv:1912.03724. Král'–Thomas (Combinatorica 2008, Thm 4) and an Oberwolfach report (16/2007) state the theorem in the form needed: no *contractible* triangles.
Below is a self-contained proof, which also yields the odd-cycle statement in section 3.

*Only if.* If e is inside, emptying that disc leaves a non-bipartite quadrangulation in G−e, which has chromatic number 4 (Youngs).
*If.* Lift to the sphere, with antipodal map σ. e lifts to e₁, e₂; deleting them makes hexagons F₁, F₂ = σF₁.
1. We want h with steps ±1 on edges, winding 0 on quads, +6 on F₁, −6 on F₂. Dually: 6 edge-disjoint dual paths F₁→F₂, the unused edges
   being oriented as Eulerian circuits.
2. If the paths do not exist, a face set D ∋ F₁, ∌ F₂ has at most 5 boundary edges, so at most 4 by parity. Posimodularity,
   d(D)+d(σD) ≥ d(D∖σD)+d(σD∖D), gives X = D∖σD with at most 4. The boundary of X is an even subgraph of a simple bipartite graph, so a 4-cycle.
   X and σX are disjoint, so X projects to a disc of the projective plane bounded by a 4-cycle and containing e: excluded.
3. Symmetrise: g = (dh + σ*dh)/2 ∈ {0,±1}. The zero set Z is even at every face. Integrating along the lift of W and its image gives ∫_W g = ±3, odd,
   so Z meets W evenly and is null-homologous. Two one-sided closed trails in the dual always meet, so every component of Z is null-homologous.
   Its Eulerian circuit lifts to two trails T, σT; orient T and carry the orientation to σT. Now g is ±1 everywhere and σ-invariant.
4. h mod 3 is a proper colouring of the lift minus e₁,e₂. It descends since ∫_W g = ±3 ≡ 0. ∎

*Data:* the "iff" holds for all 30,180 edges of the 1,727 maps with n ≤ 10 (`edge_check.cpp`).

## 3. T3: |G,K₃| = 1 for every G
Lower bound: Youngs, or T1. Upper bound: empty separating contractible 4-cycles until none is left, giving G₀; T2 gives a 3-colouring of G₀−e for any e.
Put the discs back one at a time. Let the 4-cycle be abcd and A∋a,c, B∋b,d the two sides of the disc.
- If a=c in colour, keep b,d and give the rest of B any other colour, all of A the colour of a. Symmetric if b=d.
- Otherwise the cycle is improper, so e is on it, say e=ab with colours a=b=1, c=2, d=3. Colour A∖a with 2 and B∖b with 3. ∎

So **|G,K₂| is unbounded on this class while |G,K₃| is always 1.** (w is at least the vertex odd-cycle transversal, which Esperet–Stehlík show can be ≥ √n.)

The proof of T2 also works for C_{2k+1}: if 2k−1 deleted edges merge 2k faces into a (4k+2)-gon, and no face set X with X∩σX=∅ containing its lift has fewer
than 4k+2 boundary edges, then |G,C_{2k+1}| ≤ 2k−1, so T1 is tight when w ≥ 2k−1.

## 4. T4: Petersen target P: min(3,w) ≤ |G,P| ≤ |G,C₅|
Upper bound: C₅→P. Lower bound: suppose |S| ≤ 2 < w. By the count in T1 the non-trivial faces are one face with cyclically reduced image of length ≤ 8, or at most two hexagons.
- One face: its image is conjugate to W², of reduced length ≥ 2·5 = 10. Contradiction.
- Two hexagons: in H₁(P;Z), 2[W] = ±[h₁]±[h₂]. All coordinates are even, so h₁, h₂ are the same 6-cycle and [W] ∈ {0, ±[h₁]}, which has even length. Contradiction. ∎

## 4b. T5: |G,P| versus |G,C₅|
**If |G,P| ≤ 3 then |G,P| = |G,C₅|. In general they differ.**

*Proof.* Let G−S → P with |S| = |G,P| < w (if it equals w, then |G,C₅| ≤ w finishes). If only one face F of G−S is wound (non-trivial in π₁(P)), then every disc
X ⊇ F with X∩σX = ∅ has boundary image conjugate to that of F, i.e. to W², so |∂X| ≥ 10; the T2 argument gives G−S → C₅.
With |S| ≤ 3 and several wound faces, the lengths are (6,6), (6,8) or (6,6,6). None has signed classes summing to 2[W] with |W| odd: enumerated in
`petersen_relations.py`; for (6,6,6), by hand, h₁△h₂ = h₃ would need a subgraph with 9 edges in which every edge is in two of the hexagons:
the theta graph θ(3,3,3) or a graph with ≤ 7 vertices and 9 edges, and neither exists with girth 5 in P. ∎

The first multi-face relations cost 4 deletions, with faces (6,10), (6,6,8), (6,6,6,6), and they are realised:

**Counterexample (n = 12, 22 edges).** Faces `0134 0145 7054 9462 214B 4798 A431 4970 8924 A421 62B4` (A=10, B=11).
Exact values: K₃ 1, Petersen **4**, C₅ **5**, C₇ 6, K₂ 6. Found by `petersen_search.cpp`; confirmed by `verify_counterexample.py`, which shares no code and
enumerates edge subsets. n = 12 is smallest: |G,P| = |G,C₅| on all 9,146 maps with n ≤ 11.

## 4c. T6: only the odd girth matters while few edges are deleted
**If H has odd girth 2k+1 and |G,H| < λ(H) − 4, then |G,H| = |G,C_{2k+1}|.** Proof in the paper (Lemma `lem:one_face`, Theorem `thm:one_face`): two wound faces
would cost λ(H) − 4 deletions; with one wound face every separating cycle has length ≥ 4k+2, and the T2 flow argument gives G−S → C_{2k+1}.
Corollary: |G,H| = 1 for every H with a triangle and no 4-cycle. `one_face_check.cpp`: six targets, 346 maps (n ≤ 9), no violations.
In fact equality held in all those cases, so this data does not test how sharp the condition is.
Gap search: a random search up to n = 16 (4 runs, 60 s each) found |G,C₅| − |G,P| = 1 often, never 2.

## 5. Data: exhaustive, `quad.cpp` → `quad_n11.txt`
All 9,146 maps with n ≤ 11, generated from K₄ by vertex splitting. Complete, because every G with n ≥ 5 has a face contraction to a smaller one: take an innermost non-facial contractible 4-cycle (or all of the surface);
inside it is a vertex x of degree ≤ 3, since interior degrees average below 4. Degree 2: contract x into an opposite vertex. Degree 3 with neighbours a,b,c and p opposite across
a,b: contraction x→p fails only if p~c; then pbxc and paxc are contractible 4-cycles, hence facial by minimality, and x's three faces close up to a sphere: contradiction.
Independent checks: `recount.py` (different generator, n ≤ 7: 1, 1, 4, 14 maps) and `cross_check.py` (all six exact values on those 20 maps by subset enumeration) agree.
Zero violations of T1. |G,K₃|=1 always. T1 for C₅ is not always sharp: values 4 and 5 occur against a bound of 3, always at odd girth 3.

`c5_formula.cpp`: the guess |G,C₅| = min(w, max(3, τ₃)), τ₃ = triangle transversal, is **false**; first failure at n = 9 (w,τ₃,|G,C₅|) = (4,3,4). It is a lower bound,
and fails for 88 of the 9,146 maps.

Grötzsch graph (w = 4): T1+T3 give lower bounds 1, 3, 4 for K₃, C₅, C₇; the MILP values show they are exact. The SDP in `../exact_formula` gives 0, 2, 2.

## 6. Where it does not help
- Surfaces other than the sphere and projective plane: the winding argument needs the class of W to be forced by the faces. On the torus it is free, and quadrangulations can be 3-chromatic.
- Dense sources (K_n, L(K_n), Kneser): embeddings carry little information. The relevant topology there is the box complex, and it certifies |G,H| ≥ 1, not a count.

## 7. Next
1. A min-max formula for |G,C₅|. When fewer than min(w,9) edges are deleted only one face is wound, so it is a single-face cut problem.
2. How large can |G,C₅| − |G,P| be?
3. Even-faced graphs with longer faces, and projective pentagulations.

## Literature
- Youngs, JGT 21 (1996); Gimbel–Thomassen, Trans. AMS 349 (1997): 3-colourability on the projective plane.
- Esperet–Stehlík, arXiv:1509.07716: edge-width and odd cycle transversals.
- Naserasr–Pujol–Wang, arXiv:2606.25644 (June 2026): winding numbers and circular chromatic gaps. Closest in method; a keyword scan of its text found no edge-deletion counts.
- Simonyi–Tardos, arXiv:1912.03724, p. on critical edges: attributes edge-criticality when all contractible 4-cycles are faces to Gimbel–Thomassen.
- Wrochna, JCTB 122 (2017): π₁ of square-free targets. DeVos–Goddyn–Mohar–Vertigan–Zhu, Trans. AMS 357 (2005): colouring–flow duality.
  Read in the authors' draft (sfu.ca/~mdevos/papers/cos.pdf); the published version may differ. Its Theorem 3.3 (even faces of length ≤ r, odd type ⇒ χ_c ≥ 2+4/(r−2)) gives
  the face of length ≥ 4k+2 in T1 for odd cycles, so there only the edge count is ours. Its Lemma 5.1 (Eulerian orientation, parity mod 4) is close to steps 2–3 of T2/T6.
  T3–T6 and edge-deletion counts do not appear in it.
- T2 is known and T3 is a short step from it. For T1, T4, T5, T6 I found no source in nine searches; that is not proof of novelty.
