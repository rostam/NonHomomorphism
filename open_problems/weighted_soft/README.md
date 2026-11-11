# Weighted, signed and soft versions (2026-11-11)

The definitions of the paper use unit edge costs, and `γ(G,H)` is infinite when
`G` does not map to `H`. This directory checks the extensions written up in
Section "Weighted, Signed and Soft Versions" of `Paper/paper.tex`.

## Statements

`|G,H|_w` is the least total weight of an edge set `S` with `G - S → H`.

| # | Statement | Paper label | Lean |
|---|-----------|-------------|------|
| W0 | Transfer bound with real weights: if `Σ_i λ_i w_i(φ_i⁻¹(e)) ≤ w(e)` for every edge `e` of `G`, then `Σ_i λ_i |F_i,H|_{w_i} ≤ |G,H|_w` | `thm:wpacking` | `wpacking_bound` |
| W1 | Blow-up with vertex multiplicities `t(v)`: `|G[t],K| = |G,K|_w` with `w(uv) = t(u)t(v)` | `thm:wblowup` | no |
| W2 | Cartesian additivity with weights `a(h)·w_G` on the `G`-fibres and `b(g)·w_H` on the `H`-fibres, for hom-idempotent `K` | `cor:wcarry` (2) | no |
| W3 | Clique partitions with one weight per clique; line graphs of bipartite graphs with a cost `c_v` per node: `Σ_v c_v (C(d_v,2) − t(d_v,r))` | `cor:wcarry` (1) | no |
| S1 | Frustration index of a signed graph = `|G_σ,K_2|`, where `G_σ` subdivides the positive edges | `prop:signed` | no |
| S2 | Signatures switching-equivalent to all-negative have frustration `|G,K_2|` | `prop:signed` | no |
| G1 | Soft concentration `γ_k(G,H) = min γ(G − S,H)` over `|S| ≤ k`; `γ* = γ_{|G,H|}` | `def:soft` | `softGamma` |
| G2 | `|G,K| ≤ k + γ_k(G,H)·|H,K|`, in particular `|G,K| ≤ |G,H| + γ*(G,H)·|H,K|` | `prop:soft` (2) | `nhf_le_add_softGamma_mul` |
| G3 | Pigeonhole, composition, `γ*(G,K_2)` = max-cut, `γ*(K_n,K_m)` | `prop:soft` (1), (3)–(5) | no |
| M1 | `ρ(G,H) = max_w |G,H|_w / w(E(G))`, `s = 1 − ρ`: `s(G,H)·s(H,K) ≤ s(G,K)`, and `d = 1 − s(G,H)·s(H,G)` is a metric on homomorphism classes (the Färnqvist–Jonsson–Thapper distance) | `thm:ratio`, `thm:ratio_metric` | `sep_mul_le`, `rdist_triangle`, `rdist_eq_zero_iff` |

G2 is the triangle-type inequality that does hold for the non-homomorphism
factor; `thm:no_triangle` shows the factor `γ*` cannot be dropped.

## Checks

`verify_weighted.py` checks W1, W2, W3, S1 and S2 by exhaustive search over all
maps on small graphs (22 s). All pass.

`soft_gamma.py` computes `|G,H|` and the curve `k ↦ γ_k(G,H)` by mixed-integer
programming (HiGHS through scipy). Output of the run, with the pigeonhole bound
`⌈(|E(G)| − k)/|E(H)|⌉` in brackets:

| G | H | \|G,H\| | k: γ_k (pigeonhole) |
|---|---|---|---|
| P | K3 | 0 | 0: 6 (5), 1: 5 (5), 2: 5 (5), 3: 4 (4) |
| P | C5 | 2 | 2: 4 (3), 3: 3 (3), 4: 3 (3), 5: 2 (2) |
| P | K2 | 3 | 3: 12 (12), 4: 11 (11), 5: 10 (10), 6: 9 (9) |
| K6 | K3 | 3 | 3: 4 (4), 4: 4 (4), 5: 4 (4), 6: 3 (3) |
| K7 | K3 | 5 | 5: 6 (6), 6: 6 (5), 7: 5 (5), 8: 5 (5) |
| K8 | K3 | 7 | 7: 9 (7), 8: 8 (7), 9: 7 (7), 10: 6 (6) |
| C8 | K3 | 0 | 0: 4 (3), 1: 3 (3), 2: 2 (2), 3: 2 (2) |
| C11 | K3 | 0 | 0: 5 (4), 1: 4 (4), 2: 3 (3), 3: 3 (3) |
| C7 | C5 | 0 | 0: 3 (2), 1: 2 (2), 2: 1 (1), 3: 1 (1) |
| Q4 | K3 | 0 | 0: 12 (11), 1: 12 (11), 2: 10 (10), 3: 10 (10) |
| K4 | K3 | 1 | 1: 2 (2), 2: 2 (2), 3: 1 (1), 4: 1 (1) |
| K33 | K3 | 0 | 0: 6 (3), 1: 4 (3), 2: 3 (3), 3: 2 (2) |
| cubic20 | K3 | 0 | 0: 12 (10), 1: 11 (10), 2: 10 (10), 3: 9 (9) |

Observations:

- The values at `k = 0` agree with the paper (`γ(P,K_3) = 6`, `γ(C_n,K_3)`,
  `γ(Q_4,K_3) = 12`, `γ(K_{3,3},K_3) = 6`, `3⌈n/6⌉ = 12` for the cubic graph).
- `γ*(K_n,K_3)` agrees with `prop:soft` (5): 4, 6, 9 for `n = 6, 7, 8`.
- A parity excess over the pigeonhole bound disappears after one deletion for
  `P` and the cycles, and after two for `Q_4` and `K_{3,3}`.
- `K_4 ↛ K_3`, so `γ = ∞`, but `γ* = 2`.

The MILP is slow beyond about 30 vertices; `cubic20` at `k = 2` hit the time
limit with the value 10, which equals the pigeonhole bound and is therefore
optimal.

## Not done

- No approximation algorithm or FPT statement.
- Directed targets and targets with loops (needed for blockmodels with ties
  inside a role, and for ferromagnetic Potts targets) are not treated.
- No weighted version of `γ`.
