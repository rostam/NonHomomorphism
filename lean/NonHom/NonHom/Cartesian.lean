import NonHom.Packing

/-!
# Cartesian products

**Theorem.** For all `G`, `H`, `K`: `|G □ H, K| ≥ |V(H)|·|G,K| + |V(G)|·|H,K|`, with equality
when `K □ K → K` (`K` is hom-idempotent).

Complete graphs and all circulant graphs (in particular odd cycles) are hom-idempotent via
`(a, b) ↦ a + b`.
-/

open SimpleGraph Finset

namespace NonHom

set_option linter.unusedSectionVars false

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]
  {K : SimpleGraph X}

theorem load_boxProdLeft_le (y : W) (p q : V × W) :
    load (G.boxProdLeft H y).toHom s(p, q) ≤ if y = p.2 ∧ p.2 = q.2 then 1 else 0 := by
  split_ifs with h
  · exact load_le_one_of_injective _ (G.boxProdLeft H y).injective _
  · rw [Nat.le_zero]
    by_contra hne
    obtain ⟨a, b, -, hab⟩ := exists_edge_of_load_ne_zero _ hne
    apply h
    have e1 : (G.boxProdLeft H y).toHom a = (a, y) := rfl
    have e2 : (G.boxProdLeft H y).toHom b = (b, y) := rfl
    rw [e1, e2, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> exact ⟨rfl, rfl⟩

theorem load_boxProdRight_le (x : V) (p q : V × W) :
    load (G.boxProdRight H x).toHom s(p, q) ≤ if x = p.1 ∧ p.2 ≠ q.2 then 1 else 0 := by
  split_ifs with h
  · exact load_le_one_of_injective _ (G.boxProdRight H x).injective _
  · rw [Nat.le_zero]
    by_contra hne
    obtain ⟨a, b, hadj, hab⟩ := exists_edge_of_load_ne_zero _ hne
    apply h
    have e1 : (G.boxProdRight H x).toHom a = (x, a) := rfl
    have e2 : (G.boxProdRight H x).toHom b = (x, b) := rfl
    rw [e1, e2, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2
    · exact ⟨rfl, hadj.ne⟩
    · exact ⟨rfl, hadj.ne'⟩

/-- **Lower bound**, valid for every target. -/
theorem nhf_boxProd_lower :
    (Fintype.card W : ℕ∞) * nhf G K + (Fintype.card V : ℕ∞) * nhf H K ≤ nhf (G □ H) K := by
  apply le_nhf
  intro S hS
  have h1 := packing_sum (F := fun _ : W => G) (fun y => (G.boxProdLeft H y).toHom) (fun _ => 1) S hS
  have h2 := packing_sum (F := fun _ : V => H) (fun x => (G.boxProdRight H x).toHom) (fun _ => 1) S hS
  simp only [Nat.cast_one, one_mul, sum_const, card_univ, nsmul_eq_mul] at h1 h2
  refine (add_le_add h1 h2).trans ?_
  have key : ∀ e : Sym2 (V × W), (∑ y : W, load (G.boxProdLeft H y).toHom e) +
      ∑ x : V, load (G.boxProdRight H x).toHom e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | _ p q =>
      calc (∑ y : W, load (G.boxProdLeft H y).toHom s(p, q)) +
            ∑ x : V, load (G.boxProdRight H x).toHom s(p, q)
          ≤ (∑ y : W, if y = p.2 ∧ p.2 = q.2 then 1 else 0) +
            ∑ x : V, if x = p.1 ∧ p.2 ≠ q.2 then 1 else 0 :=
            add_le_add (sum_le_sum fun y _ => load_boxProdLeft_le y p q)
              (sum_le_sum fun x _ => load_boxProdRight_le x p q)
        _ ≤ 1 := by by_cases hpq : p.2 = q.2 <;> simp [hpq]
  have : (∑ e ∈ S, ∑ y : W, load (G.boxProdLeft H y).toHom e) +
      ∑ e ∈ S, ∑ x : V, load (G.boxProdRight H x).toHom e ≤ S.card := by
    rw [← sum_add_distrib]
    calc _ ≤ ∑ _e ∈ S, 1 := sum_le_sum fun e _ => key e
      _ = S.card := by simp
  exact_mod_cast this

/-- **Upper bound** for hom-idempotent targets. -/
theorem nhf_boxProd_upper [Nonempty V] [Nonempty W] (m : K □ K →g K) :
    nhf (G □ H) K ≤ (Fintype.card W : ℕ∞) * nhf G K + (Fintype.card V : ℕ∞) * nhf H K := by
  classical
  have hW : (Fintype.card W : ℕ∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hV : (Fintype.card V : ℕ∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hG : nhf G K = ⊤
  · rw [hG, ENat.mul_top hW, top_add]; exact le_top
  by_cases hH : nhf H K = ⊤
  · rw [hH, ENat.mul_top hV, add_top]; exact le_top
  obtain ⟨S, ⟨f⟩, hS⟩ := exists_nhf_eq hG
  obtain ⟨T, ⟨g⟩, hT⟩ := exists_nhf_eq hH
  let D : Finset (Sym2 (V × W)) :=
    ((univ : Finset W) ×ˢ S).image (fun z => z.2.map fun a => (a, z.1)) ∪
    ((univ : Finset V) ×ˢ T).image (fun z => z.2.map fun c => (z.1, c))
  have hhom : Nonempty ((G □ H).deleteEdges ↑D →g K) := by
    refine ⟨m.comp ⟨fun p => (f p.1, g p.2), fun {p q} hpq => ?_⟩⟩
    rw [deleteEdges_adj, boxProd_adj] at hpq
    obtain ⟨hadj, hD⟩ := hpq
    rw [boxProd_adj]
    rcases hadj with ⟨ha, he⟩ | ⟨ha, he⟩
    · refine Or.inl ⟨f.map_rel ?_, by rw [he]⟩
      rw [deleteEdges_adj]
      refine ⟨ha, fun hmem => hD ?_⟩
      simp only [D, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe, mem_product,
        mem_univ, true_and]
      refine Or.inl ⟨(p.2, s(p.1, q.1)), hmem, ?_⟩
      simp only [Sym2.map_mk]
      rw [show q = (q.1, p.2) from Prod.ext rfl he.symm]
    · refine Or.inr ⟨g.map_rel ?_, by rw [he]⟩
      rw [deleteEdges_adj]
      refine ⟨ha, fun hmem => hD ?_⟩
      simp only [D, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe, mem_product,
        mem_univ, true_and]
      refine Or.inr ⟨(p.1, s(p.2, q.2)), hmem, ?_⟩
      simp only [Sym2.map_mk]
      rw [show q = (p.1, q.2) from Prod.ext he.symm rfl]
  refine (nhf_le_card D hhom).trans ?_
  rw [← hS, ← hT]
  have : D.card ≤ Fintype.card W * S.card + Fintype.card V * T.card := by
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact card_image_le.trans (by simp [card_product])
    · exact card_image_le.trans (by simp [card_product])
  exact_mod_cast this

/-- **Cartesian product theorem.** If `K □ K → K` then
`|G □ H, K| = |V(H)|·|G,K| + |V(G)|·|H,K|`. -/
theorem nhf_boxProd [Nonempty V] [Nonempty W] (m : K □ K →g K) :
    nhf (G □ H) K = (Fintype.card W : ℕ∞) * nhf G K + (Fintype.card V : ℕ∞) * nhf H K :=
  le_antisymm (nhf_boxProd_upper m) nhf_boxProd_lower

/-! ### Hom-idempotent targets -/

/-- Complete graphs on a group are hom-idempotent. -/
def topHomIdem (Γ : Type*) [AddGroup Γ] :
    (⊤ : SimpleGraph Γ) □ (⊤ : SimpleGraph Γ) →g (⊤ : SimpleGraph Γ) where
  toFun p := p.1 + p.2
  map_rel' := by
    intro p q h
    rw [boxProd_adj] at h
    rw [top_adj] at *
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e]; exact fun h' => h (add_right_cancel h')
    · rw [e]; exact fun h' => h (add_left_cancel h')

/-- Circulant graphs on a commutative group are hom-idempotent. -/
def circulantHomIdem {Γ : Type*} [AddCommGroup Γ] (s : Set Γ) :
    circulantGraph s □ circulantGraph s →g circulantGraph s where
  toFun p := p.1 + p.2
  map_rel' := by
    intro p q h
    rw [boxProd_adj] at h
    rcases h with ⟨h, e⟩ | ⟨h, e⟩
    · rw [e]; exact circulantGraph_adj_translate.mpr h
    · rw [e, add_comm q.1, add_comm q.1]; exact circulantGraph_adj_translate.mpr h

/-- Cartesian products into complete graphs (max-`r`-cut is additive). -/
theorem nhf_boxProd_top [Nonempty V] [Nonempty W] (r : ℕ) [NeZero r] :
    nhf (G □ H) (⊤ : SimpleGraph (Fin r)) =
      (Fintype.card W : ℕ∞) * nhf G (⊤ : SimpleGraph (Fin r)) +
      (Fintype.card V : ℕ∞) * nhf H (⊤ : SimpleGraph (Fin r)) :=
  nhf_boxProd (topHomIdem (Fin r))

/-- Cartesian products into circulant graphs, in particular into cycles. -/
theorem nhf_boxProd_circulant [Nonempty V] [Nonempty W] {Γ : Type*} [AddCommGroup Γ] (s : Set Γ) :
    nhf (G □ H) (circulantGraph s) =
      (Fintype.card W : ℕ∞) * nhf G (circulantGraph s) +
      (Fintype.card V : ℕ∞) * nhf H (circulantGraph s) :=
  nhf_boxProd (circulantHomIdem s)

theorem nhf_boxProd_cycle [Nonempty V] [Nonempty W] (m : ℕ) :
    nhf (G □ H) (cycleGraph (m + 1)) =
      (Fintype.card W : ℕ∞) * nhf G (cycleGraph (m + 1)) +
      (Fintype.card V : ℕ∞) * nhf H (cycleGraph (m + 1)) := by
  rw [cycleGraph_eq_circulantGraph]; exact nhf_boxProd_circulant _

/-- **Mixed rook's graphs** `K_a □ K_b`: only the clique number of the target matters. -/
theorem nhf_rook_mixed (a b r : ℕ) [NeZero a] [NeZero b] (hr : 0 < r) {Y : Type*}
    {T : SimpleGraph Y} [DecidableEq Y] (hcf : T.CliqueFree (r + 1))
    (hK : (⊤ : SimpleGraph (Fin r)) →g T) :
    nhf ((⊤ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin b))) T =
      ((b * (a.choose 2 - turanNumber a r) + a * (b.choose 2 - turanNumber b r) : ℕ) : ℕ∞) := by
  have : NeZero r := ⟨hr.ne'⟩
  apply le_antisymm
  · refine (nhf_le_of_hom_target hK).trans ?_
    rw [nhf_boxProd_top, nhf_top_top a r hr, nhf_top_top b r hr]
    simp only [Fintype.card_fin]
    exact_mod_cast le_rfl
  · refine le_trans ?_ (nhf_boxProd_lower (K := T))
    rw [nhf_top_clique a r hr hcf hK, nhf_top_clique b r hr hcf hK]
    simp only [Fintype.card_fin]
    exact_mod_cast le_rfl

end NonHom
