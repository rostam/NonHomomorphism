# Round-1 digest of the five reports (world of graphs)

## CRITIC (literature)
- EFJT (DMTCS 2015) already has: s via LP, edge-transitive formula, s(H,K_n) via Turan => d(K_inf,G)=1/omega essentially theirs; circular-clique constant regions and jumps at 2+1/k; conjecture "constant regions tile the space" (Sec 6.2); every rational in (1/2,1] is s(K2,G); chi_H(G)=1/s(H,G).
- No metric/topology on the hom order found anywhere => all topology (clopen up-sets, non-compact, nowhere locally compact, irrationals, C1) novel; C1 should be framed as refining EFJT's tiling question.
- |K(2k+1,k),K2| likely in Poljak-Tuza 1987 (max bipartite subgraphs of Kneser graphs). Width = Erdos function is a reformulation (cite BCLLP CPC 2021 "Making K_{r+1}-free graphs r-partite", Sudakov 2007, BCL arXiv 2103.14179).
- Novel gaps: robust Hedetniemi rho(GxH,K_n)=min(...) (nothing in literature); quantitative Lovasz-Kneser T2; width functions for other target families; local-global (bounded-degree) continuity of rho; "metric fractal property" analogue of Fiala-Hubicka-Long-Nesetril.

## VISIONARY
1. Quantum world: s_q via synchronous quantum strategies; d_q pseudometric <= d; s_q(G,K2) = chi_v/(2(chi_v-1)) (vector chromatic number, = theta' of complement) checked on 8 graphs; conjecture inf s/s_q = alpha_GW (Goemans-Williamson as classical->quantum distortion); Hadamard graphs give d_q=0<d; MIP*=RE suggests d_q uncomputable. Prior risk: Helton-Mousavi-Nezhadi-Paulsen-Russell "synchronous values of games".
2. Robust Hedetniemi: s(GxH,K)=max(s(G,K),s(H,K)) i.e. approximate-colourability balls are prime filters; holds on quantum K2 axis (Godsil-Roberson-Samal-Severini); exact tests W5xC5, MoserxC5 agree; W5xC7 not converged.
3. Lawvere/Isbell: q Lawvere metric, profile embedding = Yoneda, P = Isbell envelope; magnitude of finite sub-worlds.
4. Thermodynamic: residual entropy S0(G,H) refines omega-determined energies.
5. Approximation-resistance landscape; 6. persistent homology (low).

## EXACT-VALUE THEORIST
1. THEOREM: G = Cay(F_q^d, nonzero multiples of a projective point set P, N points): |G,K_q| = n(q-1)/2 * min_hyperplane |P cap pi| (= via max codeword weight of the code C_P). Upper: colour by a.x; lower: simplex eigenvalue bound, lambda_min = (q-1)N - q w_max. New: Brouwer-Haemers SRG(81,20,1,6): |BH,K3|=81; every ovoid in PG(3,q): q^4(q-1)/2. Contains folded cubes, Clebsch.
2. CONJECTURE: Kneser |K(n,k),K_r| attained by "centre colourings" (classes = sets meeting centre C_i, last = sets inside the rest); block formula matches MILP on K(5,2),K(6,2),K(7,2),K(7,3),K(8,3) all r; for k=2 centre (not block) colourings needed (annealing). Ratio form of T2: rho(K(n,k),K_r) = C(n-r+1,2k)/C(n,2k). Explains |K(6,2),K3|=3.
3. |SG(n,k),K_{chi-1}| = 1 for Schrijver graphs (tested (5,2)-(9,4)).
4. Circular profiles x -> |G,K_x| for Petersen (3,2 never 1) and Grotzsch.
- Warning: fixing two adjacent vertices to different colours in a deletion MILP is invalid.

## METRIC GEOMETER (blueprint)
- North pole K_inf (d=1/omega: terraced latitudes, balls about K_inf are principal up-sets ↑K_r, cap diameter <= 2/r); South pole K2 (d(K2,G)=1-1/fcc(G)); southern caps {odd girth>2k+1} clopen but diameter >= 3/4 - o(1).
- Spine: circular line; dist(G, spine) <= 1/2; shadow interval [omega_c, chi_c].
- Theorem A: dist(G,↑T)=rho(T,G) attained at G⊔T; dist(G,↓T)=rho(G,T) attained at GxT; both maps 1-Lipschitz: profile coordinates are distances to continents.
- Theorem B: lattice squares {GxH,G,H,G⊔H} are l_inf rectangles for D; order intervals [a,b] have D-diameter q(b,a).
- Theorem C: finite classes with an edge ≅ Q (Sierpinski); spine closure in P is a Cantor set (double-arrow at rationals).
- Theorem D: infinite Assouad dimension at every scale (from vt_local).
- Theorem E: G(n,p) -> K_inf for fixed p; G(n,n^{-alpha}) -> ghost gamma_r (r=ceil(2/alpha)) in P, not in completion; laws not tight.
- Conjectures: completion minus K1 ≅ Baire space; sup dist(G,spine)=1/2; horizon fibration by graphons; uniform non-doubling; no finite chart.
- Computation (17 cores, exact): far from ultrametric; delta ~ 0.06 diam; MDS 70% on latitude axis.

## BUILDER (map)
- 35 cores + K_inf, 1130/1190 rho certified exact (column generation + MILP, bounds propagated by submultiplicativity), 60 open pairs (midpoints).
- Omega-stratified: triangle-free vs omega>=3, every cross distance >= 1/3; omega=2 splits into odd-girth>=7 corner and C5 region. First MDS axis corr 0.93 with 1/omega.
- Globally tree-like (delta/diam 0.14 vs Euclidean 0.26, NJ tree stress 0.059) but only due to strata; inside a stratum not tree-like. MDS stress 1D .30 2D .16 3D .10 5D .05; correlation dim ~1.8.
- Möbius8 ≅ K_{8/3}, Möbius12 ≅ K_{12/5}; d(K_x,K3) = 1/3 for all landmarks x<3.
- Files: world/map/world_map.html (interactive), PNGs, rho.jsonl, summary.json.
- Proposed lemma: d(G,H) >= 1 - t(omega(G),omega(H))/C(omega(G),2) for omega(G) > omega(H) (explains 1/3 barrier).
