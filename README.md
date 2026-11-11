# Non-Homomorphism Factors and the Concentration Parameter in Graph Homomorphisms

**Author:** Mohammad Ali Rostami

This repository contains the paper, a Lean 4 formalization of its theorems, source code, and computational experiments for studying two measures associated with graph homomorphisms: the *non-homomorphism factor* $|G,H|$ and the *concentration parameter* $\gamma(G,H)$.

---

## Overview

A **homomorphism** from graph $G$ to graph $H$ is a function $f\colon V(G)\to V(H)$ such that $\{u,v\}\in E(G)$ implies $\{f(u),f(v)\}\in E(H)$. We write $G\to H$ when such a function exists. A proper $k$-colouring of $G$ exists if and only if $G\to K_k$, so $G\to H \Rightarrow \chi(G)\le\chi(H)$.

This project studies:
1. **Non-homomorphism factor** $|G,H|$: the minimum number of edges to remove from $G$ so that a homomorphism $G\to H$ exists.
2. **Concentration parameter** $\gamma(G,H)$: the minimum, over all homomorphisms $f\colon G\to H$, of the maximum number of $G$-edges mapped to any single $H$-edge.

## Key Results

### Non-Homomorphism Factor

The non-homomorphism factor $|G,H|$ was introduced by Khoshkha [[1]](#1). Key properties:
- $H_1 \to H_2 \Rightarrow |G,H_1| \geq |G,H_2|$ for every graph $G$
- $H_1 \leftrightarrow H_2 \Rightarrow |G,H_1| = |G,H_2|$ for every $G$
- If $f\colon G_1 \to G_2$ is edge-injective, then $|G_1,H| \leq |G_2,H|$ for every $H$

**Turán connection.** We prove $|K_n,K_m| = \binom{n}{2} - t(n,m)$ via Turán's theorem, where $t(n,m)$ is the number of edges in the Turán graph $T(n,m)$. In particular, $|K_{n+1},K_n|=1$ for all $n\ge 1$.

| $\|K_n,K_m\|$ | $K_2$ | $K_3$ | $K_4$ | $K_5$ | $K_6$ |
|:---:|:---:|:---:|:---:|:---:|:---:|
| $K_2$ | 0 | 0 | 0 | 0 | 0 |
| $K_3$ | 1 | 0 | 0 | 0 | 0 |
| $K_4$ | 2 | 1 | 0 | 0 | 0 |
| $K_5$ | 4 | 2 | 1 | 0 | 0 |
| $K_6$ | 6 | 3 | 2 | 1 | 0 |
| $K_7$ | 9 | 5 | 3 | 2 | 1 |

**General lower bound.** For any graphs $G$ and $H$:
$$|G,H| \ge \max\left(0,\ |E(G)|-t(|V(G)|,\chi(H))\right)$$

**Diverse source graphs.** The table below gives $|G,H|$ for a range of well-known graphs against five targets. Values were computed by the branch-and-bound solver in `parameter_fast_check/src/bin/table.rs`; entries marked "—" exceeded the time budget.

| $G$ | $\chi$ | $\|E\|$ | $K_2$ | $K_3$ | $K_4$ | $K_5$ | $C_5$ | Petersen |
|:---|:---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| $C_5$ | 3 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |
| $C_7$ | 3 | 7 | 1 | 0 | 0 | 0 | 0 | 0 |
| Petersen | 3 | 15 | 3 | 0 | 0 | 0 | 2 | 0 |
| Octahedron $K_{2,2,2}$ | 3 | 12 | 4 | 0 | 0 | 0 | 4 | 4 |
| Grötzsch $M(4)$ | 4 | 20 | 4 | 1 | 0 | 0 | 3 | 3 |
| Kneser $K(6,2)$ | 4 | 45 | 15 | 3 | 0 | 0 | 15 | — |
| Icosahedron | 4 | 30 | 10 | 3 | 0 | 0 | 10 | 10 |
| Dodecahedron | 3 | 30 | 6 | 0 | 0 | 0 | 3 | — |
| Paley $P(13)$ | 5 | 39 | 13 | 5 | 1 | 0 | 13 | — |
| Heawood | 2 | 21 | 0 | 0 | 0 | 0 | 0 | — |

**Observations from the table:**
- The $K_5$ column is uniformly 0 since every graph above has $\chi \le 5$.
- Heawood is bipartite ($\chi=2$), so it maps to $K_2$ for free; by the chain $K_2\to C_5\to\text{Petersen}$, all five columns would be 0.
- For Kneser $K(6,2)$, Icosahedron, and Octahedron: $|G,C_5|=|G,K_2|$. Even though $C_5$ is a richer target than $K_2$, the minimum cut needed is identical — bipartiteness is the bottleneck for these graphs.
- For Dodecahedron: $|G,C_5|=3 < 6=|G,K_2|$. Since $\chi(\text{Dodecahedron})=3$, three edge removals suffice to reach a $C_5$-coloring without going all the way to bipartite.
- Paley $P(13)$: $|G,C_5|=|G,K_2|=13=\lceil|E|/3\rceil$, showing a tight three-way tie between the $K_2$ and $C_5$ bottlenecks.

### Concentration Parameter

We introduce the **concentration parameter** $\gamma(G,H)$, which measures the unavoidable edge congestion under homomorphisms. When $G\not\to H$, we set $\gamma(G,H)=+\infty$.

**Proven properties:**
- $\gamma(G,G) = 1$ for any graph with at least one edge
- **Pigeonhole bound:** $\gamma(G,H) \ge \lceil|E(G)|/|E(H)|\rceil$
- **Multiplicativity:** $\gamma(G,K) \le \gamma(G,H) \cdot \gamma(H,K)$ when $G\to H\to K$
- **Monotonicity in target:** If $H_1 \subseteq H_2$ and $G\to H_1$, then $\gamma(G,H_2) \le \gamma(G,H_1)$
- **Bound on non-homomorphism factor:** If $G\to H$, then $|G,K| \le \gamma(G,H) \cdot |H,K|$

**d-Regularity formula.** For a $d$-regular graph $G$ on $n$ vertices with $\chi(G)=3$:
$$\gamma(G,K_3) = \frac{d}{2} \cdot M, \quad M = \min\left\lbrace\max(s_1,s_2,s_3) : s_1+s_2+s_3=n,\quad s_i\ge 0,\quad s_1\equiv s_2\equiv s_3\pmod{2}\right\rbrace$$

**Exact cycle formula** (proved in Lean):
$$\gamma(C_n, K_3) = \begin{cases} \lceil n/3 \rceil & \text{if } n \not\equiv 2 \pmod{3} \\\\ \lceil n/3 \rceil + 1 & \text{if } n \equiv 2 \pmod{3} \end{cases}$$

| $C_n$ | $\|E\|$ | $\|C_n,K_3\|$ | $\gamma(C_n,K_3)$ | Pigeonhole |
|:---:|:---:|:---:|:---:|:---:|
| $C_3$ | 3 | 0 | 1\* | 1 |
| $C_4$ | 4 | 0 | 2\* | 2 |
| $C_5$ | 5 | 0 | 3 | 2 |
| $C_6$ | 6 | 0 | 2\* | 2 |
| $C_7$ | 7 | 0 | 3\* | 3 |
| $C_8$ | 8 | 0 | 4 | 3 |
| $C_9$ | 9 | 0 | 3\* | 3 |

(\* = achieves pigeonhole bound)

**Complete bipartite graphs:** $\gamma(K_{n,n}, K_3) = n\cdot\lceil n/2\rceil$.

**Petersen graph:**

| $H$ | $\|E(H)\|$ | $\|P,H\|$ | $\gamma(P,H)$ | Pigeonhole |
|:---:|:---:|:---:|:---:|:---:|
| $K_2$ | 1 | 3 | $+\infty$ | — |
| $K_3$ | 3 | 0 | 6 | 5 |
| $K_4$ | 6 | 0 | 4 | 3 |
| $K_5$ | 10 | 0 | 2 | 2 |

The value $\gamma(P,K_3)=6$ exceeds the pigeonhole bound of 5 due to the parity obstruction in the $d$-regularity formula ($n=10$, $d=3$).

### The Symmetric Combination $m(G,H)$

Define $m(G,H) = \max(|G,H|,\,|H,G|)$. This function is non-negative, satisfies $m(G,G)=0$, is symmetric, and $m(G,H)=0$ iff $G$ and $H$ are homomorphically equivalent (i.e., $\operatorname{core}(G) \cong \operatorname{core}(H)$).

**The triangle inequality fails.** Contrary to a prior claim by Khoshkha [[1]](#1), $m$ does *not* satisfy the triangle inequality:
$$m(K_7,K_3) = 5 > 4 = m(K_7,K_5) + m(K_5,K_3)$$

A systematic search found **108 counterexample triples** among complete graphs with at most 10 vertices.

### Extended Results

**Irregular source graphs:**
- **Friendship graphs** $F_k$: $\gamma(F_k, K_3) = k$ — exactly achieves the pigeonhole bound $\lceil 3k/3 \rceil = k$.
- **Book graphs** $B_k$: $\gamma(B_k, K_3) = k$ but $|B_k, K_2| = 1$, demonstrating that $\gamma$ (local congestion) and $|G,H|$ (global fragility) capture fundamentally different properties.
- **Wheel graphs** $W_n$: $\gamma$ strictly exceeds the pigeonhole bound due to the high-degree hub vertex (e.g., $\gamma(W_7, K_3) = 6$ vs. pigeonhole of 4).
- **Complete multipartite graphs:** $\gamma(K_{a,b,c}, K_3) = \max(ab, ac, bc)$.

**Odd-cycle targets:** for odd $m$ and $C_n\to C_m$, $\gamma(C_n,C_m)$ is the least $M\equiv n \pmod 2$ with $mM\ge n$. So $\gamma(C_6,C_5)=2$ even though $5\nmid 6$. More generally, for $d$-regular $G$ and $f\colon G\to C_m$ the load of the edge $\{c,c+1\}$ is $\tfrac d2 s_c$, where $s_c$ is an alternating sum of class sizes; hence $\gamma(G,C_m)\ge\tfrac d2 M_m(n)$.

### Named Graph Families

These hold for **every** target $H$ of the stated clique number $r$, not only for $K_2$ or $K_r$. All are proved in Lean. Here $t(n,r)$ is the Turán number.

| Source graph | Result |
|:---|:---|
| Complete graph $K_n$ | $\|K_n,H\|=\binom n2-t(n,r)$ |
| Hamming graph $H(d,n)$ (HyperX, rook's graphs) | $\|H(d,n),H\|=d\,n^{d-1}\bigl(\binom n2-t(n,r)\bigr)$ |
| Line graph $L(G)$, $G$ $d$-regular with a proper $d$-edge-colouring | $\|L(G),H\|=n\bigl(\binom d2-t(d,r)\bigr)$; kagome, checkerboard and pyrochlore lattices via König's theorem |
| Triangular graph $J(n,2)=L(K_n)$, $n-1=qr+s$ | $\|L(K_n),K_r\|=n\bigl(\binom{n-1}2-t(n-1,r)\bigr)+\tfrac r2[n\text{ odd}, s=0, q\text{ odd}]$ |
| Folded cube $FQ_n$, $n\ge3$ odd | $\|FQ_n,H\|=2^{n-2}$ whenever $C_n\not\to H$ |
| Tensor product $C_p\times C_q$, $3\le p\le q$ odd | $\|C_p\times C_q,H\|=2p$ if $C_q\not\to H$, else $0$ |

**The parity excess of triangular graphs.** The extra $r/2$ is a property of the target $K_r$, not of clique number $r$. For every $r\ge3$ some graph of clique number $r$ reaches the Turán value for all $n$. For $r=2$ no triangle-free target beats $K_2$ on $L(K_7)$ (exhaustive search) or $L(K_{11})$ (SAT solver); whether this holds for all $n\equiv3\pmod4$ is open.

**Concentration into $K_3$.** If $G$ is $d$-regular on $n$ vertices with an equitable proper 3-colouring, then $\gamma(G,K_3)=\tfrac d2 M(n)$ and every equitable colouring is optimal. Consequences:
- every connected cubic graph other than $K_4$ and $K_{3,3}$ has $\gamma(G,K_3)=3\lceil n/6\rceil$ (via the Chen–Lih–Wu theorem; checked on all 45,982 connected cubic graphs with up to 18 vertices);
- hypercubes: $\gamma(Q_d,K_3)=d(2^d+2)/6$ for even $d$ and $d(2^d+4)/6$ for odd $d$.

**Spectral gaps.** The Mohar–Poljak eigenvalue bound on max-cut of $J(n,2)$ is attained exactly when $n\equiv1\pmod4$, and misses by exactly one edge when $n\equiv3\pmod4$. For the Hamming graph $H(d,q)$ the max-$k$-cut eigenvalue bound is attained exactly when $k\mid q$. Both are proved in Lean without eigenvalues, by explicit quadratic-form certificates.

**Tensor products.** The quantitative Hedetniemi bound $|G\times H,K|\le\min(2|E(H)|\,|G,K|,\,2|E(G)|\,|H,K|)$ is attained whenever $H$ is arc-transitive and $G\to H$: then $|G\times H,K|=2|E(H)|\,|G,K|$ for every $K$. For example $|K_n\times K_b,H|=b(b-1)\bigl(\binom n2-t(n,k)\bigr)$ for $n\le b$ and $\omega(H)=k$. The symmetry is needed: for the paw $T$ (a triangle with a pendant edge), $|T\times T,K_2|=7<8$.

**Vertex equations.** For every $f\colon G\to H$ the loads satisfy $B_HL=D$, where $B_H$ is the unsigned incidence matrix of $H$ and $D$ the class degree sums (proved in Lean). So $D_a\le\deg_H(a)\,\mu(f)$, and loads with the same $D$ differ by an element of the lattice $\ker B_H$, of rank $|E(H)|-|V(H)|+b(H)$ with $b$ the number of bipartite components. All parity excesses of $\gamma$ come from integrality of this system.

**Degree identities.** The loads of $f\colon G\to H$ are determined by the class degree sums for every $G$ exactly when each component of $H$ is a tree or an odd unicyclic graph. This generalises the $K_3$ and odd-cycle identities.

**Other results.** A Jaeger-type bound $|L(G),L(P)|\ge$ number of leaf blocks for cubic $G$. See the paper for applications as certified solver benchmarks, frustrated magnets and network placement.

**Weighted, signed and soft versions.** The transfer bound holds with real edge weights (proved in Lean). A blow-up with vertex multiplicities $t(v)$ is the weighted instance with $w(uv)=t(u)t(v)$. The frustration index of a signed graph is $|G_\sigma,K_2|$, where $G_\sigma$ subdivides the positive edges, so every $K_2$ formula is the exact ground-state energy of a whole switching class of $\pm J$ instances. The soft parameter $\gamma_k(G,H)=\min_{|S|\le k}\gamma(G-S,H)$ is finite whenever $k\ge|G,H|$, and $|G,K|\le|G,H|+\gamma^*(G,H)\,|H,K|$ with $\gamma^*=\gamma_{|G,H|}$ (proved in Lean). See [`open_problems/weighted_soft`](open_problems/weighted_soft).

**A metric on homomorphism classes.** $m(G,H)=\max(|G,H|,|H,G|)$ is not a metric, but the normalised weighted ratio is. With $\rho(G,H)=\max_w|G,H|_w/w(E(G))$ and $s=1-\rho$, we have $s(G,H)\,s(H,K)\le s(G,K)$, so $d(G,H)=1-s(G,H)\,s(H,G)$ is a metric on homomorphism classes (proved in Lean). It is the approximability distance of Färnqvist, Jonsson and Thapper. For edge-transitive $G$, $\rho(G,H)=|G,H|/|E(G)|$, so the exact formulas give exact distances: $d(K_n,K_r)=1-t(n,r)/\binom n2$, $d(C_{2k+1},K_2)=1/(2k+1)$. The odd cycles converge to $K_2$, and the complete graphs form a Cauchy sequence with no limit.

**Applications and a solver experiment.** [`open_problems/benchmarks`](open_problems/benchmarks) contains 57 instances with proved optima in Rudy format and a run of HiGHS, a semidefinite relaxation and simulated annealing on them. The optima are easy to find (annealing: 53 of 57 in every run) and hard to certify (branch and bound: 2 of the 23 instances with at least 100 vertices), so the instances serve as ground truth for exact solvers and dual bounds, not as hard tests for heuristics. The line-graph theorem gives the exact optimum for slot or channel assignment on any bipartite network after arbitrary link failures.

### Formal Verification

Every theorem, lemma, proposition and corollary of the paper is proved in Lean 4 with Mathlib in [`lean/NonHom`](lean/NonHom), with no `sorry` and no `native_decide`. The exceptions are cited classical theorems (Chen–Lih–Wu, König and the balanced-colouring existence results) and the marked computer searches, and most of the section on weighted, signed and soft versions. [`lean/NonHom/README.md`](lean/NonHom/README.md) maps each paper label to its Lean name. Checking the theorems in Lean also found errors in an earlier version of the paper, which have been removed.

**Kneser graphs:** $K(5,2)$ (the Petersen graph) yields $\gamma(K(5,2),K_3)=6$. $K(6,2)$ has $\chi=4$, giving $|K(6,2),K_3|=3$ and $\gamma(K(6,2),K_4)=9$ (exceeding the pigeonhole bound of 8).

## Open Questions

1. **General targets.** Degree identities exist only for trees and odd unicyclic targets. For other $H$ the loads lie in a coset of $\ker B_H$; which points of it are realisable?
2. **When is the pigeonhole bound attained?** Characterise the pairs $(G,H)$ with $\gamma(G,H)=\lceil|E(G)|/|E(H)|\rceil$.
3. **Tightness of the edge-transitive bound.** For which edge-transitive $G$ is $|G,K_2|=|E(G)|/\text{odd girth}$?
4. **Triangular graphs.** Is $|L(K_n),H|=|L(K_n),K_2|$ for every triangle-free $H$ with an edge? Known for $n\not\equiv3\pmod4$, and for $n=7$ and $n=11$ by computer.
5. **Repairing $m$.** Does an edge-edit variant of $m$ satisfy the triangle inequality? The normalised weighted ratio above is a metric; is there a repair with integer values?
6. **Petersen colourings.** Is $|L(G),L(P)|$ the number of leaf blocks for every cubic $G$? The bridgeless case is Jaeger's conjecture.
7. **Tightness of the Hedetniemi bound.** It is attained when one factor is arc-transitive and the other maps to it. Is vertex-transitivity enough?

## Repository Structure

```
├── Paper/
│   ├── paper.tex              # LaTeX source of the paper
│   └── paper.pdf              # Compiled paper
├── lean/NonHom/               # Lean 4 + Mathlib formalization of the paper (41 files)
│   ├── NonHom.lean            # Root file importing every module
│   ├── NonHom/*.lean          # Definitions, Turán, Hamming, triangular, spectral, ...
│   └── README.md              # Paper label -> Lean theorem name
├── SourceCode/
│   ├── FindHomomorphisms.py   # Core homomorphism finder (partition-based, Python/NetworkX)
│   ├── homomorphism.py        # Homomorphism utilities
│   ├── analysis.py            # Theoretical analysis: γ(C_n,K_3) via DP, d-regularity, triangle-inequality search
│   ├── extended_experiments.py# Extended experiments: wheels, friendship/book graphs, Kneser, non-complete targets
│   ├── TestHomomorphism.py    # Unit tests for homomorphism algorithms
│   ├── any_homomorphism_to_triangle.py  # Triangle homomorphism analysis
│   ├── vis_fast.py            # Graph6 file aggregation utility
│   ├── diff.py                # Set difference on graph files
│   ├── gset_subtaction.py     # Graph set subtraction on .g6 files
│   ├── *.g6                   # Graph6 test data (n2 through n8, trees/no-trees variants)
│   ├── CPP/
│   │   ├── main.cpp           # C++ homomorphism & non-homomorphism factor (backtracking DFS)
│   │   ├── experiments.cpp    # C++ computational experiments (complete tables, γ computation)
│   │   └── CMakeLists.txt
│   └── RustFiles/
│       └── homomorphism/
│           └── src/main.rs    # Rust homomorphism finder (petgraph, backtracking)
├── parameter_fast_check/      # Fast |G,H|_0 engine (bitmask + branch-and-bound + rayon)
│   └── src/
│       ├── lib.rs             # Graph type, graph builders/catalogue, solver, graph6 reader
│       ├── main.rs            # CLI experiment runner
│       └── bin/table.rs       # Generates the |G,H|_0 table above
└── nonhom_gui/                # Desktop GUI front-end (egui/eframe)
    └── src/
        ├── main.rs            # Window setup
        ├── app.rs             # Explore and Table tabs
        ├── view.rs            # Graph + layout state per canvas
        ├── draw.rs            # Canvas rendering and mouse editing
        └── job.rs             # Background search & batch jobs
```

## Build & Run

### Lean
```bash
cd lean/NonHom
lake exe cache get   # download prebuilt Mathlib
lake build
```
Requires [elan](https://github.com/leanprover/elan); the toolchain (Lean 4.35.0) is pinned in `lean-toolchain`.

### Python
```bash
cd SourceCode
python -m unittest TestHomomorphism.py         # Run tests
python FindHomomorphisms.py                    # Core homomorphism finder
python analysis.py                             # Theoretical analysis & verification
python extended_experiments.py                 # Extended computational experiments
```
Dependencies: `networkx`, `more_itertools`, `matplotlib`

### C++
```bash
cd SourceCode/CPP
cmake -B cmake-build-debug
cmake --build cmake-build-debug
./cmake-build-debug/CPP
```
Requires C++26 (GCC 13+/Clang 17+) and CMake 3.31+.

### Rust
```bash
cd SourceCode/RustFiles/homomorphism
cargo run --release
```

### $|G,H|_0$ engine (Rust)
```bash
cd parameter_fast_check
cargo run --release                 # CLI experiment suite
cargo run --release --bin table     # regenerate the table above
cargo test --release                # 84 unit tests
```
The engine lives in `src/lib.rs` and is shared by the CLI, the table generator
and the GUI: bitmask adjacency (≤ 64 vertices), branch-and-bound over all
mappings $f\colon V(G)\to V(H)$, parallelised with rayon.

### Desktop GUI (Rust)
```bash
cd nonhom_gui
cargo run --release
```

An interactive explorer for $|G,H|_0$:

- **Explore tab.** Pick $G$ and $H$ from the graph catalogue (complete, cycle,
  Petersen $+k$ edges, generalized Petersen, grid, complete bipartite,
  circulant, Mycielski, Kneser, octahedron, icosahedron, dodecahedron, Heawood,
  Möbius–Kantor, Pappus, Paley), or paste a line of a `.g6` file. Computing
  $|G,H|_0$ colours each $G$-vertex by its image in $H$ — so a homomorphism
  shows up as a proper colouring — and draws the edges that must be removed as
  dashed red. Edges of $H$ are drawn heavier the more $G$-edges land on them,
  and the busiest one is reported: for a genuine homomorphism that value is an
  upper bound for the concentration $\gamma(G,H)$.
- **Editing.** Click one vertex then another to add or remove that edge, drag
  vertices to rearrange, add or delete vertices. This is the quickest way to
  reproduce experiments like "Petersen $+k$ edges".
- **Table tab.** Builds a whole $|G,H|_0$ matrix in the background with a
  per-cell time limit; cells cut short are shown as $\le$ bound. Results copy
  out as Markdown or CSV.

Searches run on a worker thread with a live best-so-far readout and a cancel
button, so a long run never freezes the window.

## References

<a id="1">[1]</a>
K. Khoshkha, *Nonhomomorphism Factors*, M.Sc. thesis, Sharif University of Technology, 2005. [Thesis link](http://library.sharif.ir/parvan/resource/286721/)

<a id="2">[2]</a>
A. Daneshgar and H. Hajiabolhassan, "Circular colouring and algebraic no-homomorphism theorems," *European Journal of Combinatorics*, vol. 28, no. 6, pp. 1843–1853, 2007. [DOI](https://doi.org/10.1016/j.ejc.2006.04.010)

<a id="3">[3]</a>
A. Daneshgar and H. Hajiabolhassan, "Graph homomorphisms through random walks," *Journal of Graph Theory*, vol. 44, pp. 15–38, 2003.

<a id="4">[4]</a>
P. Hell and J. Nešetřil, *Graphs and Homomorphisms*, Oxford University Press, 2004.

<a id="5">[5]</a>
Y. Shitov, "Counterexamples to Hedetniemi's conjecture," *Annals of Mathematics*, vol. 190, no. 2, pp. 663–667, 2019.
