import NonHom.Regular

/-!
# The vertex equations for loads (Theorem `thm:vertex_eq` of the paper)

For every homomorphism `f : G → H` and every vertex `a` of `H`, the loads of the edges of `H`
at `a` add up to the degree sum of the colour class `f⁻¹(a)`:

  `∑_{y ∼ a} load f {a,y} = ∑_{f v = a} deg v`.

In matrix form `B_H · L = D`, with `B_H` the unsigned vertex-edge incidence matrix of `H`.

* `degsum_eq_sum_load`: the vertex equations.
* `degsum_le_degree_mul_mu`, `regular_card_le_degree_mul_mu`: the vertex pigeonhole bound
  `D_a ≤ deg_H(a)·μ(f)`.
* `InLoadKernel`, `load_sub_inLoadKernel`: two homomorphisms with the same class degree sums
  have loads that differ by an element of the kernel of `B_H`.
* `load_eq_of_kernel_trivial`: if that kernel is trivial, the class degree sums determine the
  loads.
-/

open SimpleGraph Finset

namespace NonHom

variable {V V' W : Type*} [Fintype V] [Fintype V']
  [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph V'} [DecidableRel G'.Adj]
  {H : SimpleGraph W} [DecidableRel H.Adj]

/-- **Vertex equations.**  The degree sum of the colour class of `a` is the sum of the loads of
the edges of `H` at `a`. -/
theorem degsum_eq_sum_load (f : G →g H) (a : W) :
    ∑ v ∈ univ.filter (fun v => f v = a), G.degree v =
      ∑ y ∈ H.neighborFinset a, load f s(a, y) := by
  rw [← card_darts_fst_color, card_darts_fst_color_eq_sum]
  rw [← sum_subset (subset_univ (H.neighborFinset a))]
  · refine sum_congr rfl fun y hy => ?_
    rw [mem_neighborFinset] at hy
    exact (load_eq_card_darts f hy.ne).symm
  · intro y _ hy
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro d - ⟨h1, h2⟩
    apply hy
    rw [mem_neighborFinset, ← h1, ← h2]
    exact f.map_rel d.adj

/-- **Vertex pigeonhole bound.**  `D_a ≤ deg_H(a)·μ(f)`. -/
theorem degsum_le_degree_mul_mu (f : G →g H) (a : W) :
    ∑ v ∈ univ.filter (fun v => f v = a), G.degree v ≤ H.degree a * mu f := by
  rw [degsum_eq_sum_load f a]
  calc ∑ y ∈ H.neighborFinset a, load f s(a, y) ≤ ∑ _y ∈ H.neighborFinset a, mu f :=
        sum_le_sum fun y _ => load_le_mu f _
    _ = H.degree a * mu f := by simp [card_neighborFinset_eq_degree]

/-- For `d`-regular `G`: `d·|f⁻¹(a)| ≤ deg_H(a)·μ(f)`. -/
theorem regular_card_le_degree_mul_mu {d : ℕ} (hreg : G.IsRegularOfDegree d) (f : G →g H)
    (a : W) : d * (univ.filter (fun v => f v = a)).card ≤ H.degree a * mu f := by
  have h := degsum_le_degree_mul_mu f a
  rw [sum_congr rfl (fun v _ => hreg.degree_eq v)] at h
  simpa [mul_comm] using h

/-- `z` lies in the kernel of the unsigned incidence matrix of `H`: at every vertex the values
of `z` on the incident edges add up to zero. -/
def InLoadKernel (H : SimpleGraph W) [DecidableRel H.Adj] (z : Sym2 W → ℤ) : Prop :=
  ∀ a, ∑ y ∈ H.neighborFinset a, z s(a, y) = 0

/-- Two homomorphisms into `H`, possibly from different graphs, with the same class degree sums
have loads that differ by an element of the kernel. -/
theorem load_sub_inLoadKernel (f : G →g H) (f' : G' →g H)
    (hD : ∀ a, ∑ v ∈ univ.filter (fun v => f v = a), G.degree v =
      ∑ v ∈ univ.filter (fun v => f' v = a), G'.degree v) :
    InLoadKernel H (fun e => (load f e : ℤ) - load f' e) := by
  intro a
  have h1 := degsum_eq_sum_load f a
  have h2 := degsum_eq_sum_load f' a
  rw [sum_sub_distrib]
  have : (∑ y ∈ H.neighborFinset a, (load f s(a, y) : ℤ)) =
      ∑ y ∈ H.neighborFinset a, (load f' s(a, y) : ℤ) := by
    have := (h1.symm.trans (hD a)).trans h2
    exact_mod_cast this
  rw [this, sub_self]

/-- If the kernel of the incidence matrix of `H` is trivial on the edges of `H`, the class degree
sums determine all loads. -/
theorem load_eq_of_kernel_trivial
    (hH : ∀ z : Sym2 W → ℤ, InLoadKernel H z → ∀ e ∈ H.edgeSet, z e = 0)
    (f : G →g H) (f' : G' →g H)
    (hD : ∀ a, ∑ v ∈ univ.filter (fun v => f v = a), G.degree v =
      ∑ v ∈ univ.filter (fun v => f' v = a), G'.degree v)
    {e : Sym2 W} (he : e ∈ H.edgeSet) : load f e = load f' e := by
  have := hH _ (load_sub_inLoadKernel f f' hD) e he
  have h : (load f e : ℤ) = load f' e := by linarith
  exact_mod_cast h

/-- Sanity check: for `K₃` the kernel is trivial, so the criterion recovers the degree identity
of Lemma `lem:degree_identity`. -/
theorem inLoadKernel_K3_trivial (z : Sym2 (Fin 3) → ℤ)
    (hz : InLoadKernel (⊤ : SimpleGraph (Fin 3)) z) :
    ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, z e = 0 := by
  have n0 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 0 = {1, 2} := by decide
  have n1 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 1 = {0, 2} := by decide
  have n2 : (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 = {0, 1} := by decide
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  rw [n0, sum_pair (by decide)] at h0
  rw [n1, sum_pair (by decide)] at h1
  rw [n2, sum_pair (by decide)] at h2
  rw [Sym2.eq_swap (a := 1) (b := 0)] at h1
  rw [Sym2.eq_swap (a := 2) (b := 0), Sym2.eq_swap (a := 2) (b := 1)] at h2
  intro e he
  induction e with
  | h x y =>
    rw [mem_edgeSet, top_adj] at he
    fin_cases x <;> fin_cases y <;> simp at he ⊢ <;>
      first
        | linarith
        | (rw [Sym2.eq_swap]; linarith)

end NonHom
