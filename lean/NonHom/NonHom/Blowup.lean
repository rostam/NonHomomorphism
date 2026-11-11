import NonHom.CliquePartition

/-!
# Blow-ups

The blow-up `G[T]` replaces every vertex of `G` by a copy of the set `T`; it is
`G.comap Prod.fst` on `V × T`.

**Theorem.** `|G[T], K| = |T|²·|G,K|` for every target `K`.

The upper bound deletes all copies of an optimal deletion set. The lower bound is the weighted
transfer bound applied to the `|T|^n` sections `v ↦ (v, σ v)`; every edge of `G[T]` lies in
exactly `|T|^{n-2}` of them.
-/

open SimpleGraph Finset

namespace NonHom

set_option linter.unusedSectionVars false

variable {V T X : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
  {G : SimpleGraph V} [DecidableRel G.Adj] {K : SimpleGraph X}

/-- The blow-up of `G` by `T`. -/
abbrev blow (G : SimpleGraph V) (T : Type*) : SimpleGraph (V × T) := G.comap Prod.fst

/-- The section of the blow-up given by `σ`. -/
def sect (G : SimpleGraph V) (σ : V → T) : G →g blow G T := ⟨fun v => (v, σ v), fun h => h⟩

theorem sect_injective (σ : V → T) : Function.Injective (sect G σ) :=
  fun _ _ h => congrArg Prod.fst h

/-- Sections through two prescribed points: `N·|T|² = |T|^n`. -/
theorem card_sections {a b : V} (hab : a ≠ b) (i j : T) :
    (univ.filter fun σ : V → T => σ a = i ∧ σ b = j).card * Fintype.card T ^ 2 =
      Fintype.card T ^ Fintype.card V := by
  let s : V → Finset T := fun v => if v = a then {i} else if v = b then {j} else univ
  have hs : (univ.filter fun σ : V → T => σ a = i ∧ σ b = j) = Fintype.piFinset s := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, s]
    constructor
    · rintro ⟨h1, h2⟩ v
      split_ifs with h h'
      · subst h; simpa using h1
      · subst h'; simpa using h2
      · exact mem_univ _
    · intro h
      have ha := h a
      have hb := h b
      simp only [↓reduceIte] at ha
      simp only [hab.symm, ↓reduceIte] at hb
      exact ⟨by simpa using ha, by simpa using hb⟩
  rw [hs, Fintype.card_piFinset]
  have hcard : ∀ v, (s v).card = if v ∈ ({a, b} : Finset V) then 1 else Fintype.card T := by
    intro v
    simp only [s, mem_insert, mem_singleton]
    by_cases h : v = a
    · simp [h]
    · by_cases h' : v = b
      · subst h'; simp [h]
      · simp [h, h']
  rw [prod_congr rfl fun v _ => hcard v, prod_ite, prod_const_one, one_mul, prod_const]
  have h2 : (univ.filter fun v => v ∈ ({a, b} : Finset V)).card = 2 := by
    rw [filter_mem_eq_inter, univ_inter, card_pair hab]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => v ∈ ({a, b} : Finset V))
  rw [h2, card_univ] at h3
  rw [← pow_add, ← h3, add_comm]

theorem load_sect_le (σ : V → T) (p q : V × T) :
    load (sect G σ) s(p, q) ≤ if σ p.1 = p.2 ∧ σ q.1 = q.2 then 1 else 0 := by
  split_ifs with h
  · exact load_le_one_of_injective _ (sect_injective σ) _
  · rw [Nat.le_zero]
    by_contra hne
    obtain ⟨a, b, -, hab⟩ := exists_edge_of_load_ne_zero _ hne
    apply h
    have e1 : sect G σ a = (a, σ a) := rfl
    have e2 : sect G σ b = (b, σ b) := rfl
    rw [e1, e2, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> exact ⟨rfl, rfl⟩

theorem load_sect_eq_zero (σ : V → T) {p q : V × T} (hpq : p.1 = q.1) :
    load (sect G σ) s(p, q) = 0 := by
  by_contra hne
  obtain ⟨a, b, hadj, hab⟩ := exists_edge_of_load_ne_zero _ hne
  have e1 : sect G σ a = (a, σ a) := rfl
  have e2 : sect G σ b = (b, σ b) := rfl
  rw [e1, e2, Sym2.eq_iff] at hab
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 
  · exact hadj.ne (by simpa using hpq)
  · exact hadj.ne' (by simpa using hpq)

/-- **Lower bound.** -/
theorem nhf_blow_lower [Nonempty T] :
    ((Fintype.card T ^ 2 : ℕ) : ℕ∞) * nhf G K ≤ nhf (blow G T) K := by
  classical
  have hT : 0 < Fintype.card T := Fintype.card_pos
  have hone : nhf G K ≤ nhf (blow G T) K :=
    nhf_le_of_edge_injective (sect G (fun _ => Classical.arbitrary T))
      fun _ _ _ _ h => Sym2.map.injective (sect_injective _) h
  by_cases hn : 2 ≤ Fintype.card V
  · apply le_nhf
    intro S hS
    have h1 := packing_sum (F := fun _ : V → T => G) (fun σ => sect G σ) (fun _ => 1) S hS
    simp only [Nat.cast_one, one_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun] at h1
    have key : ∀ e : Sym2 (V × T), ∑ σ : V → T, load (sect G σ) e ≤
        Fintype.card T ^ (Fintype.card V - 2) := by
      intro e
      induction e using Sym2.ind with
      | _ p q =>
        by_cases hpq : p.1 = q.1
        · simp [load_sect_eq_zero _ hpq]
        · calc ∑ σ : V → T, load (sect G σ) s(p, q)
              ≤ ∑ σ : V → T, if σ p.1 = p.2 ∧ σ q.1 = q.2 then 1 else 0 :=
                sum_le_sum fun σ _ => load_sect_le σ p q
            _ = (univ.filter fun σ : V → T => σ p.1 = p.2 ∧ σ q.1 = q.2).card := by
                rw [card_filter]
            _ = Fintype.card T ^ (Fintype.card V - 2) := by
                have hc := card_sections hpq p.2 q.2
                have : Fintype.card T ^ Fintype.card V =
                    Fintype.card T ^ (Fintype.card V - 2) * Fintype.card T ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel hn]
                rw [this] at hc
                exact Nat.eq_of_mul_eq_mul_right (by positivity) hc
    have h2 : ∑ e ∈ S, ∑ σ : V → T, load (sect G σ) e ≤
        Fintype.card T ^ (Fintype.card V - 2) * S.card := by
      calc _ ≤ ∑ _e ∈ S, Fintype.card T ^ (Fintype.card V - 2) := sum_le_sum fun e _ => key e
        _ = _ := by simp [mul_comm]
    have h3 : ((Fintype.card T ^ (Fintype.card V - 2) : ℕ) : ℕ∞) *
        (((Fintype.card T ^ 2 : ℕ) : ℕ∞) * nhf G K) ≤
        ((Fintype.card T ^ (Fintype.card V - 2) : ℕ) : ℕ∞) * (S.card : ℕ∞) := by
      rw [← mul_assoc]
      have e : ((Fintype.card T ^ (Fintype.card V - 2) : ℕ) : ℕ∞) * ((Fintype.card T ^ 2 : ℕ) : ℕ∞) =
          ((Fintype.card T ^ Fintype.card V : ℕ) : ℕ∞) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hn]
      rw [e]
      refine le_trans ?_ (le_trans h1 ?_)
      · push_cast; exact le_rfl
      · exact_mod_cast h2
    refine (ENat.mul_le_mul_left_iff ?_ (ENat.natCast_ne_top _)).mp h3
    exact_mod_cast (pow_pos hT _).ne'
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    by_cases hx : nhf G K = ⊤
    · rw [hx] at hone
      rw [top_le_iff.mp hone]; exact le_top
    · obtain ⟨S, ⟨h⟩, -⟩ := exists_nhf_eq hx
      have : nhf G K = 0 :=
        nhf_eq_zero_of_hom ⟨h, fun {a b} hadj => absurd (Subsingleton.elim a b) hadj.ne⟩
      rw [this, mul_zero]; exact bot_le

/-- **Upper bound.** -/
theorem nhf_blow_upper [Nonempty T] [Nonempty X] :
    nhf (blow G T) K ≤ ((Fintype.card T ^ 2 : ℕ) : ℕ∞) * nhf G K := by
  classical
  have hT : ((Fintype.card T ^ 2 : ℕ) : ℕ∞) ≠ 0 := by
    exact_mod_cast (pow_pos Fintype.card_pos 2).ne'
  by_cases hx : nhf G K = ⊤
  · rw [hx, ENat.mul_top hT]; exact le_top
  obtain ⟨S, ⟨f⟩, hS⟩ := exists_nhf_eq hx
  let D : Finset (Sym2 (V × T)) := (S ×ˢ (univ : Finset (T × T))).image
    fun z => s((z.1.out.1, z.2.1), (z.1.out.2, z.2.2))
  have hhom : Nonempty ((blow G T).deleteEdges ↑D →g K) := by
    refine ⟨⟨fun p => f p.1, fun {p q} hpq => f.map_rel ?_⟩⟩
    rw [deleteEdges_adj] at hpq ⊢
    obtain ⟨hadj, hD⟩ := hpq
    refine ⟨hadj, fun hmem => hD ?_⟩
    have hout : s((s(p.1, q.1) : Sym2 V).out.1, (s(p.1, q.1) : Sym2 V).out.2) = s(p.1, q.1) :=
      Quot.out_eq _
    simp only [D, coe_image, Set.mem_image, mem_coe, mem_product, mem_univ, and_true]
    rw [Sym2.eq_iff] at hout
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(s(p.1, q.1), (p.2, q.2)), hmem, by rw [h1, h2]⟩
    · exact ⟨(s(p.1, q.1), (q.2, p.2)), hmem, by rw [h1, h2]; exact Sym2.eq_swap⟩
  refine (nhf_le_card D hhom).trans ?_
  rw [← hS]
  have : D.card ≤ Fintype.card T ^ 2 * S.card := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_prod, mul_comm, sq]
  exact_mod_cast this

/-- **Blow-up theorem.** `|G[T], K| = |T|²·|G,K|`. -/
theorem nhf_blow [Nonempty T] [Nonempty X] :
    nhf (blow G T) K = ((Fintype.card T ^ 2 : ℕ) : ℕ∞) * nhf G K :=
  le_antisymm nhf_blow_upper nhf_blow_lower

/-- **Complete multipartite graphs** `K_{n×t}`: `|K_{n×t}, H| = t²·(C(n,2) - t(n,r))` for every
`H` of clique number `r`. -/
theorem nhf_multipartite (n t r : ℕ) [NeZero t] (hr : 0 < r) {W : Type*} {H : SimpleGraph W}
    [DecidableEq W] (hcf : H.CliqueFree (r + 1)) (hK : (⊤ : SimpleGraph (Fin r)) →g H) :
    nhf (blow (⊤ : SimpleGraph (Fin n)) (Fin t)) H =
      ((t ^ 2 * (n.choose 2 - turanNumber n r) : ℕ) : ℕ∞) := by
  have : Nonempty W := ⟨hK ⟨0, hr⟩⟩
  rw [nhf_blow, nhf_top_clique n r hr hcf hK, Fintype.card_fin]
  push_cast; rfl

end NonHom
