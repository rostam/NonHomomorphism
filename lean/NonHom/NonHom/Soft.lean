import NonHom.Gamma
import NonHom.OpenProblems

/-!
# Soft and weighted versions (Section `sec:weighted` of the paper)

* `nhf_le_card_add_nhf_deleteEdges`: `|G,K| ≤ |S| + |G - S, K|`.
* `nhf_le_card_add_mu_mul`: for `f : G - S → H`, `|G,K| ≤ |S| + μ(f)·|H,K|`.
* `softGamma G H k`: the soft concentration parameter `γ_k(G,H)`, the least `γ(G - S, H)` over
  edge sets `S` with at most `k` elements.
* `nhf_le_add_softGamma_mul`: Proposition `prop:soft` (2), `|G,K| ≤ k + γ_k(G,H)·|H,K|`.
* `wnhf G w H`: the weighted factor `|G,H|_w`, and `wpacking_bound`: Theorem `thm:wpacking`.
-/

open SimpleGraph Finset

namespace NonHom

variable {V W X : Type*}

section delete

variable [DecidableEq V] {G : SimpleGraph V} {K : SimpleGraph X}

/-- Deleting `S` first costs at most `|S|`: `|G,K| ≤ |S| + |G - S, K|`. -/
theorem nhf_le_card_add_nhf_deleteEdges (S : Finset (Sym2 V)) :
    nhf G K ≤ S.card + nhf (G.deleteEdges ↑S) K := by
  by_cases htop : nhf (G.deleteEdges ↑S) K = ⊤
  · rw [htop]; simp
  obtain ⟨T, ⟨g⟩, hT⟩ := exists_nhf_eq htop
  rw [← hT]
  have hEq : G.deleteEdges ↑(S ∪ T) = (G.deleteEdges ↑S).deleteEdges ↑T := by
    rw [deleteEdges_deleteEdges, coe_union]
  have hg : Nonempty (G.deleteEdges ↑(S ∪ T) →g K) := ⟨hEq ▸ g⟩
  calc nhf G K ≤ ((S ∪ T).card : ℕ∞) := nhf_le_card _ hg
    _ ≤ S.card + T.card := by exact_mod_cast card_union_le S T

end delete

section soft

variable [Fintype V] [DecidableEq V] [DecidableEq W] [Nonempty X]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- Soft transfer bound for one repair: if `f : G - S → H` then
`|G,K| ≤ |S| + μ(f)·|H,K|`. -/
theorem nhf_le_card_add_mu_mul (S : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (↑S : Set (Sym2 V))).Adj]
    (f : G.deleteEdges (↑S : Set (Sym2 V)) →g H) :
    nhf G K ≤ S.card + (mu f : ℕ∞) * nhf H K := by
  refine (nhf_le_card_add_nhf_deleteEdges S).trans ?_
  gcongr
  by_cases hE : (G.deleteEdges (↑S : Set (Sym2 V))).edgeSet.Nonempty
  · exact nhf_le_mu_mul f hE
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    have h0 : nhf (G.deleteEdges (↑S : Set (Sym2 V))) K = 0 := by
      rw [nhf_eq_zero_iff]
      obtain ⟨x⟩ := ‹Nonempty X›
      refine ⟨⟨fun _ => x, ?_⟩⟩
      intro u v huv
      have : s(u, v) ∈ (G.deleteEdges (↑S : Set (Sym2 V))).edgeSet := huv
      rw [hE] at this
      exact absurd this (Set.notMem_empty _)
    rw [h0]; exact bot_le

open Classical in
/-- The soft concentration parameter `γ_k(G,H)`: the least `γ(G - S, H)` over all edge sets `S`
with at most `k` elements. -/
noncomputable def softGamma (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : ℕ∞ :=
  ⨅ S : {S : Finset (Sym2 V) // S.card ≤ k}, gamma (G.deleteEdges (↑S.1 : Set (Sym2 V))) H

/-- `γ_k` is non-increasing in `k`. -/
theorem softGamma_anti {k k' : ℕ} (h : k ≤ k') : softGamma G H k' ≤ softGamma G H k := by
  unfold softGamma
  exact le_iInf fun S => iInf_le_of_le ⟨S.1, S.2.trans h⟩ le_rfl

/-- Proposition `prop:soft` (2): if `γ_k(G,H)` is finite then
`|G,K| ≤ k + γ_k(G,H)·|H,K|`. -/
theorem nhf_le_add_softGamma_mul {k : ℕ} (hfin : softGamma G H k ≠ ⊤) :
    nhf G K ≤ k + softGamma G H k * nhf H K := by
  classical
  have : Nonempty {S : Finset (Sym2 V) // S.card ≤ k} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite
    (f := fun S : {S : Finset (Sym2 V) // S.card ≤ k} =>
      gamma (G.deleteEdges (↑S.1 : Set (Sym2 V))) H)
  have hS' : gamma (G.deleteEdges (↑S.1 : Set (Sym2 V))) H = softGamma G H k := hS
  have hne : Nonempty (G.deleteEdges (↑S.1 : Set (Sym2 V)) →g H) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact hfin (hS' ▸ gamma_eq_top_iff.mpr hcon)
  obtain ⟨f, hf⟩ := exists_gamma_eq hne
  rw [← hS', ← hf]
  refine (nhf_le_card_add_mu_mul S.1 f).trans ?_
  gcongr
  exact_mod_cast S.2

end soft

section weighted

open scoped ENNReal

/-- The weighted non-homomorphism factor `|G,H|_w`: the least total weight of an edge set whose
deletion leaves a graph that maps to `H`. -/
noncomputable def wnhf (G : SimpleGraph V) (w : Sym2 V → ℝ≥0∞) (H : SimpleGraph W) : ℝ≥0∞ :=
  ⨅ (S : Finset (Sym2 V)) (_ : Nonempty (G.deleteEdges ↑S →g H)), ∑ e ∈ S, w e

variable {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [DecidableEq V]
  {F : ∀ i, SimpleGraph (U i)} [∀ i, DecidableRel (F i).Adj]
  {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Weighted transfer bound with real weights** (Theorem `thm:wpacking`).  If the weighted
edges of the `F i`, pushed forward along `φ i` and scaled by `c i`, weigh at most `w e` on every
edge `e` of `G`, then `∑ i, c i * |F i, H|_{wF i} ≤ |G,H|_w`. -/
theorem wpacking_bound (φ : ∀ i, F i →g G) (wF : ∀ i, Sym2 (U i) → ℝ≥0∞)
    (w : Sym2 V → ℝ≥0∞) (c : ι → ℝ≥0∞)
    (hc : ∀ e : Sym2 V,
      ∑ i, c i * ∑ e' ∈ (F i).edgeFinset.filter (fun e' => e'.map (φ i) = e), wF i e' ≤ w e) :
    ∑ i, c i * wnhf (F i) (wF i) H ≤ wnhf G w H := by
  unfold wnhf
  refine le_iInf₂ fun S hS => ?_
  have h1 : ∀ i, (⨅ (T : Finset (Sym2 (U i))) (_ : Nonempty ((F i).deleteEdges ↑T →g H)),
      ∑ e ∈ T, wF i e) ≤
      ∑ e ∈ S, ∑ e' ∈ (F i).edgeFinset.filter (fun e' => e'.map (φ i) = e), wF i e' := by
    intro i
    refine (iInf₂_le (pullEdges (φ i) S) ⟨hS.some.comp (pullHom (φ i) S)⟩).trans ?_
    unfold pullEdges
    rw [← sum_fiberwise_of_maps_to (g := fun e' => Sym2.map (φ i) e') (t := S)
      (fun e' he' => (mem_filter.mp he').2)]
    refine le_of_eq (sum_congr rfl fun e he => sum_congr ?_ fun _ _ => rfl)
    ext e'
    simp only [mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ he⟩, h3⟩
  calc ∑ i, c i * _ ≤ ∑ i, c i *
        ∑ e ∈ S, ∑ e' ∈ (F i).edgeFinset.filter (fun e' => e'.map (φ i) = e), wF i e' :=
        sum_le_sum fun i _ => by gcongr; exact h1 i
    _ = ∑ e ∈ S, ∑ i, c i *
        ∑ e' ∈ (F i).edgeFinset.filter (fun e' => e'.map (φ i) = e), wF i e' := by
        rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ e ∈ S, w e := sum_le_sum fun e _ => hc e

end weighted

end NonHom
