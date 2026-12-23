# The world of graphs: synthesis of the five-agent discussion (Nov 28, 2026)

The five agents were an exact-value theorist, a metric geometer, a builder (map), a visionary and a literature critic. They worked through two rounds. `round1_digest.md` has the round-1 reports. The map and data are in this folder: `world_map.html` (interactive, self-contained), the PNGs, `rho.jsonl` (certified ρ bounds), and the `summary*.json` files.

## The map (35 cores + K_∞)
- 1130 of the 1190 ordered ρ values are certified exact. The other 60 are interval midpoints, all with Mycielski5, Kneser(7,3), Clebsch or Chvátal as source.
- **Geography:**
  - North pole K_∞, with latitude d(K_∞, G) = 1/ω(G).
  - South pole K₂, with d(K₂, G) = 1 − 1/fcc(G).
  - The spine is the circular line K_t.
- **Strata:**
  - ω = 2 and ω ≥ 3 are separated by ≥ 1/3.
  - Inside ω = 2, the C₅ region and the odd-girth ≥ 7 corner are separated by 1/5.
  - Globally tree-like (Gromov δ/diam 0.14 for d, 0.07 for D), but not within a stratum.
- **The log metric D = max(q(G,H), q(H,G)) embeds better than d:**
  - MDS stress, D vs d: 2D 0.12 vs 0.16, 3D 0.07 vs 0.10.
  - The first axis correlates 0.97 with 1/ω.

## Proved during the discussion (short, complete proofs)
- **Continents (geometer).** The maps G ↦ G⊔T and G ↦ G×T are 1-Lipschitz. Distances to up-sets and down-sets are attained there:
  - dist(G, ↑T) = ρ(T,G), attained at G⊔T;
  - dist(G, ↓T) = ρ(G,T), attained at G×T.
- **ℓ∞ squares.** Under D, the points {G×H, G, H, G⊔H} form an ℓ∞ rectangle. An order interval [u,v] has D-diameter q(v,u).
- **Strata lemma.**
  - If ω(G) ≥ a > ω(H), then d(G,H) ≥ d(K_a, K_{ω(H)}), sharp at H⊔K_a. The gaps between adjacent bands are 1/3, 1/6, 1/10, ….
  - Odd-girth analogue: d ≥ 1/(2k+1).
- **Topology.** The finite classes with an edge form a space homeomorphic to ℚ (Sierpiński + nowhere local compactness). Infinite Assouad dimension at every scale (from vt_local).
- **Spectral robust Hedetniemi (visionary).**
  - For regular G, H whose s(·,K_r) equals the eigenvalue bound: s(G×H,K_r) = max(s(G,K_r), s(H,K_r)).
  - New incomparable example: Clebsch × K₃.
- **Vector-chromatic eigenvalue bound (exact-value theorist).** If H has vector chromatic number t, then |G,H| ≥ (e + (t−1)nλ_min(G)/2)/t.
  - Equality for Cayley graphs on abelian groups under character conditions.
  - Corollaries: |Cay(F_q^d, F_q^*P), K_q| = (n(q−1)/2)·min_π |P∩π|.
  - New values: |Brouwer–Haemers, K₃| = 81; every ovoid in PG(3,q) gives q⁴(q−1)/2; a 25-vertex Cayley graph with |G,C₅| = 25.
- **Novelty status.**
  - The bound itself is van Dam–Sotirov (2016) and Alon–Sudakov (2000).
  - New: tightness for every projective point set, and the specific values.

## Already known (critic): do not claim
- d(K_∞,G) = 1/ω and the circular-clique jumps at 2 + 1/k are essentially in Engström–Färnqvist–Jonsson–Thapper, DMTCS 2015 (Prop 2.4, Sec 4).
- |K(2k+1,k), K₂| = ½C(2k,k) is an exercise in Matoušek, *Using the Borsuk–Ulam Theorem*, Sec 3.5. Poljak–Tuza (1987) has max-cut of Kneser graphs.
- s_vec(G,K₂) = χ_v/(2(χ_v−1)) and α_GW ≤ s/s_vec are in Šámal, "Cubical colouring", DMTCS 2015.
- The width of the ω-range is the Erdős / BCLLP function (CPC 2021). Ours is a reformulation.

## Ranked open directions (consensus)
1. **Robust Hedetniemi.**
   - Conjecture: s(G×H, K) = max(s(G,K), s(H,K)).
   - For K₂ this is x(G×H) = min x(·) for Šámal's cut-covering parameter. Šámal proves only ≤, and nobody has asked about equality.
   - Both standard relaxations (spectral and vector) satisfy it, so any counterexample must come from an integrality gap.
   - Next test: an incomparable arc-transitive pair where the eigenvalue bound is not tight (e.g. Hoffman–Singleton × K₃).
2. **Kneser beyond Kiselev–Kupavskii Problem 7.**
   - |K(n,k),K_r| for r ≤ χ−1, with the "centre colourings" conjecture. Ratio form: ρ = C(n−r+1,2k)/C(n,2k).
   - Verified on K(5,2)–K(8,3). The r = χ−1 case is their published open problem.
3. **Topology paper.**
   - Completion ≅ Baire space ⇔ the completion is zero-dimensional.
   - C1 reframed as the uniform version of EFJT's "constant regions tile the space" (Sec 6.2). Tiling is local constancy of the source coordinates on the Cantor-set closure of the spine.
4. **Exact coordinates via the vector-chromatic eigenvalue bound.** Classify when Cayley graphs on abelian groups attain it, for targets K_q, Paley graphs, C₅ and circular cliques.
5. **Quantum world d_q ≤ d.**
   - A pseudometric via synchronous strategies.
   - Hadamard graphs collapse onto K_n.
   - The left jump at 3 survives (computed χ_v along (3k−1)/k).
   - Open: is inf s/s_q = α_GW tight (Feige–Schechtman)?

## Proposed flagship paper
*The World of Graphs: a metric geography of approximate homomorphisms.* Its three parts:
- geography (poles, latitude, continents, strata, the ℚ / Cantor-spine topology);
- exact coordinates (spectral/coding and Kneser);
- robust Hedetniemi and the quantum quotient.

It would include the certified map as a figure. It should credit EFJT for the metric and its first properties.
