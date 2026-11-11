import NonHom.Generalize

/-!
# The weighted transfer bound (obstruction packing)

**Theorem.** Let `φ i : F i → G` be homomorphisms and `w i` natural weights such that every edge
`e` of `G` has total weighted load `∑ i, w i * load (φ i) e ≤ c`. Then for every `H`
`∑ i, w i * |F i, H| ≤ c * |G,H|`.

One map with `w = 1` and `c = μ(φ)` is the transfer bound `nhf_le_mu_mul`. The lower bounds for
Hamming graphs, line graphs, edge-transitive graphs, folded cubes and tensor products are all of
this form.
-/

open SimpleGraph Finset

namespace NonHom

variable {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  {V W : Type*} [DecidableEq V]
  {F : ∀ i, SimpleGraph (U i)} [∀ i, DecidableRel (F i).Adj]
  {G : SimpleGraph V} {H : SimpleGraph W}

/-- The packing inequality for one deletion set, before bounding the loads. -/
theorem packing_sum (φ : ∀ i, F i →g G) (w : ι → ℕ) (S : Finset (Sym2 V))
    (hS : Nonempty (G.deleteEdges ↑S →g H)) :
    ∑ i, (w i : ℕ∞) * nhf (F i) H ≤ ((∑ e ∈ S, ∑ i, w i * load (φ i) e : ℕ) : ℕ∞) := by
  have h1 : ∀ i, nhf (F i) H ≤ ((∑ e ∈ S, load (φ i) e : ℕ) : ℕ∞) := fun i => by
    rw [← card_pullEdges_eq_sum]; exact nhf_le_card_pullEdges (φ i) S hS
  calc ∑ i, (w i : ℕ∞) * nhf (F i) H
      ≤ ∑ i, (w i : ℕ∞) * ((∑ e ∈ S, load (φ i) e : ℕ) : ℕ∞) :=
        sum_le_sum fun i _ => by gcongr; exact h1 i
    _ = ((∑ e ∈ S, ∑ i, w i * load (φ i) e : ℕ) : ℕ∞) := by
        rw [sum_comm]; push_cast; simp_rw [mul_sum]

/-- **Weighted transfer bound**, for a given deletion set. -/
theorem packing_bound_set (φ : ∀ i, F i →g G) (w : ι → ℕ) (c : ℕ)
    (hc : ∀ e : Sym2 V, ∑ i, w i * load (φ i) e ≤ c)
    (S : Finset (Sym2 V)) (hS : Nonempty (G.deleteEdges ↑S →g H)) :
    ∑ i, (w i : ℕ∞) * nhf (F i) H ≤ ((c * S.card : ℕ) : ℕ∞) := by
  refine (packing_sum φ w S hS).trans ?_
  have : ∑ e ∈ S, ∑ i, w i * load (φ i) e ≤ c * S.card := by
    calc ∑ e ∈ S, ∑ i, w i * load (φ i) e ≤ ∑ _e ∈ S, c := sum_le_sum fun e _ => hc e
      _ = c * S.card := by simp [mul_comm]
  exact_mod_cast this

/-- **Weighted transfer bound.** -/
theorem packing_bound (φ : ∀ i, F i →g G) (w : ι → ℕ) (c : ℕ) (hc0 : 0 < c)
    (hc : ∀ e : Sym2 V, ∑ i, w i * load (φ i) e ≤ c) :
    ∑ i, (w i : ℕ∞) * nhf (F i) H ≤ (c : ℕ∞) * nhf G H := by
  by_cases htop : nhf G H = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hc0.ne')]; exact le_top
  obtain ⟨S, hS, hcard⟩ := exists_nhf_eq htop
  rw [← hcard]
  exact_mod_cast packing_bound_set φ w c hc S hS

/-- The load of an injective homomorphism on any edge is at most one. -/
theorem load_le_one_of_injective {U' : Type*} [Fintype U'] {F' : SimpleGraph U'}
    [DecidableRel F'.Adj] (f : F' →g G) (hf : Function.Injective f) (e : Sym2 V) :
    load f e ≤ 1 :=
  (load_le_mu f e).trans (mu_le_one_of_edge_injective f fun _ _ _ _ h => Sym2.map.injective hf h)

/-- A positive load comes from an edge. -/
theorem exists_edge_of_load_ne_zero {U' : Type*} [Fintype U'] {F' : SimpleGraph U'}
    [DecidableRel F'.Adj] (f : F' →g G) {e : Sym2 V} (h : load f e ≠ 0) :
    ∃ a b, F'.Adj a b ∧ s(f a, f b) = e := by
  rw [load, ← pos_iff_ne_zero, card_pos] at h
  obtain ⟨e', he'⟩ := h
  rw [mem_filter, mem_edgeFinset] at he'
  induction e' using Sym2.ind with
  | _ a b => exact ⟨a, b, he'.1, he'.2⟩

end NonHom
