# Certified benchmark instances and a solver experiment (2026-11-11)

Question: are the instances with proved optima from `Paper/paper.tex` useful as
benchmarks for Max-Cut / Max-k-Cut / Ising solvers, and are they hard?

Short answer: the optima are **easy to find and hard to certify**. They are not
hard tests for heuristics. They are useful as ground truth for dual bounds and
for exact solvers that do not terminate.

## Contents

| File | What it is |
|------|------------|
| `instances.py` | Generators and certified optima, pure Python. Each instance names the theorem its optimum comes from. |
| `run_bench.py` | Runs the three solvers and writes `results.csv` and `instances/`. |
| `instances/*.rud` | The 67 graphs in Rudy/Gset format (`n m`, then `u v 1`, 1-based). |
| `instances/manifest.csv` | Per instance: `k`, the certified minimum number of monochromatic edges, the max-k-cut, and the source theorem. |
| `results.csv` | Raw results of the run described below. |

The objective is `|G,K_k|`: the minimum number of monochromatic edges over all
`k`-colourings of the vertices. The max-k-cut is `m` minus this number.

## Instances

57 certified instances with 10 to 1024 vertices, and 10 random regular controls
with no known optimum, matched in order and degree to certified instances.

| Family | Instances | Source |
|--------|-----------|--------|
| Triangular graphs `L(K_n)`, `k = 2..6` | 10 | `thm:triangular_r` |
| Hamming and mixed Hamming graphs | 9 | `thm:hamming`, `cor:cartesian` (1) |
| Folded cubes `FQ_5 .. FQ_11` | 4 | `thm:folded` |
| Tensor products `C_p x C_q` | 4 | `thm:CpCq` |
| Tori `C_p [] C_q` | 4 | `cor:cartesian` (2) |
| Kagome, checkerboard, `L(Q_d)` | 11 | `cor:lattices`, `thm:line_exact` |
| Line graphs of random bipartite graphs | 6 | `cor:diluted` |
| Blow-ups of `P`, `C_5`, `C_7` | 4 | `thm:blowup` |
| Cartesian products with the Petersen graph | 4 | `thm:cartesian` |
| Petersen graph | 1 | `thm:PK2` |

## Solvers

- **MILP**: HiGHS through `scipy.optimize.milp`, textbook node formulation
  (`z_e >= x_u + x_v - 1` per colour), one symmetry-breaking fixing, 60 s limit.
- **SDP**: Goemans–Williamson for `k = 2`, Frieze–Jerrum for `k >= 3`, through
  `cvxpy` (Clarabel up to 130 vertices, SCS above), instances up to 260 vertices.
- **Simulated annealing**: single-vertex recolouring, geometric cooling, 300
  sweeps, 10 seeds, pure Python. Plain 1-flip descent from 10 random starts is
  reported as a baseline.

Gurobi and a quantum annealer were not available. The MILP formulation is the
weak one. This run says nothing about dedicated max-cut codes with odd-cycle
cuts (BiqMac class), which were not tried.

## Results

**Consistency.** No solver contradicted a certified optimum: no primal value was
below it and no dual bound was above it. Where the MILP proved optimality (23
instances) the proved value equals the certified one.

**Finding the optimum.**

| Method | Result on the 57 certified instances |
|--------|--------------------------------------|
| Simulated annealing | optimum in 10/10 runs on 53 instances |
| 1-flip descent | optimum in at least one of 10 runs on 44 instances, in all 10 on 10 |
| MILP incumbent after 60 s | equals the optimum on 39 instances |

The four instances where annealing missed at least once:

| Instance | n | optimum | hits | best |
|----------|---|---------|------|------|
| `FQ11_k2` | 1024 | 512 | 7/10 | 512 |
| `C15xC17_k2` | 255 | 30 | 6/10 | 30 |
| `C21xC23_k2` | 483 | 42 | 6/10 | 42 |
| `PboxPboxP_k2` | 1000 | 900 | 0/10 | 919 |

**Proving the optimum.** The MILP proved optimality on 23 of 57 certified
instances, and on 2 of the 23 with at least 100 vertices (the two kagome tori).
On the controls it proved 3 of 10. So the failure to certify comes from the
formulation, not from special structure in these instances. Example: for
`H3_7_k2` (343 vertices) the MILP stopped with bounds 90 and 1353; the certified
optimum is 1323, and annealing finds it in every run.

**SDP bound.** Lower bound on `|G,K_k|` after rounding up, on the 51 instances
that were run:

| Family | SDP bound vs optimum |
|--------|----------------------|
| Folded cubes `FQ_5, FQ_7, FQ_9` | exact |
| `L(K_n)`, `k = 2`, `n = 7, 11, 15, 19` | optimum minus 1, as `cor:spectral` predicts |
| `L(K_13)`, `k = 4` | 156 vs 158 (the parity excess `r/2`) |
| Checkerboard, `k = 2` | exact |
| Kagome, `k = 2` | 3/4 of the optimum (13.5/18, 54/72, 96/128) |
| `C_p x C_q` | 3.5, 4.0, 4.3 vs 10, 18, 30 |
| `C_p [] C_q` | 5.1, 5.0, 5.0 vs 12, 20, 32 |
| Hamming `H(3,5)`, `k = 2` | 282 vs 300 |

The bound was exact on 11 of the 51. On products of odd cycles it stays bounded
while the optimum grows linearly, so these are families with a known, growing
additive gap.

## What this supports

- Use as **ground truth** for exact solvers and for dual bounds: supported.
- Use as **hard instances for heuristics**: not supported. Only the largest
  products gave annealing any trouble.
- The table of "optimum vs naive bound" in the paper's Applications section is
  about proofs, not search: annealing finds 43 for `L(K_7)` at once, and the SDP
  stops at 42.

To hide the structure from a solver, `prop:signed` of the paper turns every
`k = 2` instance into `2^(n-1)` signed (±J) instances with the same optimum, by
switching. This was not run.

## Reproduce

```bash
pip install scipy cvxpy        # numpy and scipy >= 1.9 are enough without the SDP column
python run_bench.py --time-limit 60 --seeds 10 --jobs 6
```

The run above took under half an hour on 12 cores.
