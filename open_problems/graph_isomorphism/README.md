# Graph isomorphism and the metric d (Dec 23 2026)

Checked: https://github.com/mahdi-jfri/GraphIsomorphismLog2, a Lean 4 formalization of
Hajiaghayi and JafariRaviz, arXiv:2611.01399 (v2, 10 Nov 2026): deterministic graph isomorphism
in time n^O(log d) for maximum degree d, so n^O(log n) in general. The algorithm also returns
generators of Aut(G).

What was checked (shallow clone, commit of 6 Dec 2026):
- `Workspace/Statement/Turing.lean` (134 lines, imports only Mathlib) states the theorem for
  Mathlib's `Turing.FinTM2`. The definitions match `Challenge.lean` word for word. The only
  differences are two extra lemmas, `degreeAtMost_self` and `turingQuasipolynomialTime_of_degreeTime`.
  The statement reads correctly: a fixed machine, a constant C, the bound
  exp(C log(n+2) log(d+2)), and the output is a correct answer (an isomorphism plus Aut generators,
  or "no").
- Its own 2424 files (about 497,000 lines) contain no `sorry` outside `Challenge.lean`, and no
  `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern` or `unsafe`.
- NOT built: the build needs about 18 GB of RAM and replays CFSG (about 75,000 modules). The
  machine had about 1 GB free. So the proof itself was not checked here.

What it gives for this project (in the paper, Sections 6.4 and 7.1):
- Remark `rem:iso`: two graphs are one point of the metric space iff their cores are isomorphic.
  Deciding d(G,H)=0 is NP-hard in general (G with a triangle vs K_3), and so is approximating d
  within 1/(2|E(G)|). For inputs known to be cores it is graph isomorphism.
- Proposition `prop:orbits` (symmetry reduction): for any group of automorphisms,
  rho(G,H) = max over orbit-uniform weightings = min over distributions on maps of the largest
  orbit-averaged breaking probability. It generalizes Theorem ratio(3), the edge-transitive case.
  Aut generators, as these GI algorithms return them, give the orbits. The solver in
  `metric_topology/sep.py` already used orbits.
- Example: odd wheels W_{2k+2} (hub plus C_{2k+1}): rho(W,K_3) = 1/(2(2k+1)) and
  rho(W,K_2) = 1/3, while |W,K_2|/|E(W)| = (k+1)/(2(2k+1)) < 1/3. So unit weights are not
  optimal without edge-transitivity.

Not useful here: the degree dependence n^O(log d) of the GI bound. Computing |G,H| itself stays
NP-hard, and GI does not change that.

`orbits.py` gives exact rho from the Pareto-minimal orbit vectors by brute force over all maps
(no networkx needed). `orbits.txt` is its output: split graphs (equal to K_{a+1}, as they are
hom-equivalent) and wheels with rims C_3, C_5, C_7, C_9.
