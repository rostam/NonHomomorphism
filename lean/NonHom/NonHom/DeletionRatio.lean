import NonHom.Average

/-!
# Deletion ratios: comparing `|G,K|` with `|G,H|` when `H → K`

* `nhf_mixed`: the upper bound of the minimax theorem.  A finite family of multihomomorphisms
  `Φ i : W → T → X` with uniform seeds in `T` gives `|I|·|T|²·|G,K| ≤ p·|G,H|`, where `p` bounds
  the number of failing triples `(i, s, t)` over all pairs `a, b` of vertices of `H`.
* `nhf_joinPow`: `q·|G, H ∨ ⋯ ∨ H| ≤ |G,H|` for the join of `q ≥ 1` copies of `H`.
* `theta_ratio`: the inequality behind `κ(H,K) ≥ ϑ̄(H)/ϑ̄(K)`.
* `nhf_interpolate`: `(r+1)·|G,K_r| ≤ (r-1)·|G,K_{r-1}| + 2·|G,K_{r+1}|`.
-/

open SimpleGraph Finset

namespace NonHom

variable {V W X I T : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype T]

/-- **Upper bound by mixed strategies.** -/
theorem nhf_mixed {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} [DecidableRel K.Adj]
    [Nonempty W] [Nonempty I] [Nonempty T] (Φ : I → W → T → X)
    (hΦ : ∀ i a b, H.Adj a b → ∀ s t, K.Adj (Φ i a s) (Φ i b t)) (p : ℕ)
    (hp : ∀ a b, ∑ i, ∑ s, ∑ t, (if K.Adj (Φ i a s) (Φ i b t) then 0 else 1) ≤ p) :
    nhf G K * (Fintype.card I * Fintype.card T ^ 2 : ℕ) ≤ nhf G H * (p : ℕ) := by
  classical
  -- it suffices to treat one deletion set
  suffices h : ∀ S : Finset (Sym2 V), Nonempty (G.deleteEdges ↑S →g H) →
      nhf G K * (Fintype.card I * Fintype.card T ^ 2 : ℕ) ≤ (S.card : ℕ∞) * (p : ℕ) by
    by_cases hne : (nhfSet G H).Nonempty
    · obtain ⟨S, hS, hc⟩ := csInf_mem hne
      have h1 := h S hS
      rw [hc] at h1
      exact h1
    · have htop : nhf G H = ⊤ := by
        rw [nhf, Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]
      have hp0 : p ≠ 0 := by
        rintro rfl
        have h0 := hp (Classical.arbitrary W) (Classical.arbitrary W)
        rw [Nat.le_zero, sum_eq_zero_iff] at h0
        have h1 := h0 (Classical.arbitrary I) (mem_univ _)
        rw [sum_eq_zero_iff] at h1
        have h2 := h1 (Classical.arbitrary T) (mem_univ _)
        rw [sum_eq_zero_iff] at h2
        have h3 := h2 (Classical.arbitrary T) (mem_univ _)
        simp at h3
      rw [htop, ENat.top_mul (by exact_mod_cast hp0)]; exact le_top
  intro S ⟨h⟩
  -- the random map: choose `i`, then an independent seed for every vertex
  let F : I × (V → T) → V → X := fun q v => Φ q.1 (h v) (q.2 v)
  let S' := S.filter fun e => e ∈ G.edgeSet
  let bad : I × (V → T) → Finset (Sym2 V) := fun q => S'.filter fun e => e.map (F q) ∉ K.edgeSet
  have hbad : ∀ q, nhf G K ≤ (bad q).card := by
    intro q
    apply nhf_le_card
    refine ⟨⟨F q, fun {a b} hab => ?_⟩⟩
    rw [deleteEdges_adj] at hab
    by_cases hS : s(a, b) ∈ S
    · by_contra hn
      apply hab.2
      simp only [bad, S', mem_coe, mem_filter]
      exact ⟨⟨hS, hab.1⟩, hn⟩
    · exact hΦ _ _ _ (h.map_rel (by rw [deleteEdges_adj]; exact ⟨hab.1, by simpa using hS⟩)) _ _
  set t := Fintype.card T
  have ht : 0 < t := Fintype.card_pos
  -- expected failure of one deleted edge
  have hedge : ∀ e ∈ S', (∑ q : I × (V → T), if e.map (F q) ∉ K.edgeSet then 1 else 0) * t ^ 2
      ≤ t ^ Fintype.card V * p := by
    intro e he
    have he' := (mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨C, hC⟩ := sum_fun_two (W := T) (G.ne_of_adj he')
      have hct : t ^ Fintype.card V = C * t ^ 2 := by
        have := hC (fun _ _ => 1)
        simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_fun] at this
        rw [this, sq]
      have h1 : (∑ q : I × (V → T), if (s(u, v)).map (F q) ∉ K.edgeSet then 1 else 0)
          = C * ∑ i, ∑ a, ∑ b, (if K.Adj (Φ i (h u) a) (Φ i (h v) b) then 0 else 1) := by
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← hC (fun a b => if K.Adj (Φ i (h u) a) (Φ i (h v) b) then 0 else 1)]
        refine sum_congr rfl fun g _ => ?_
        simp only [F, Sym2.map_mk, mem_edgeSet, ite_not]
      rw [h1, hct]
      calc _ ≤ C * p * t ^ 2 := by gcongr; exact hp _ _
        _ = _ := by ring
  have hsum : (∑ q, (bad q).card) * t ^ 2 ≤ S.card * (t ^ Fintype.card V * p) := by
    simp only [bad, card_filter]
    rw [sum_comm, sum_mul]
    calc _ ≤ ∑ _e ∈ S', t ^ Fintype.card V * p := sum_le_sum hedge
      _ = S'.card * (t ^ Fintype.card V * p) := by simp
      _ ≤ _ := by gcongr; exact filter_subset _ _
  obtain ⟨q, -, hq⟩ := exists_min_image (univ : Finset (I × (V → T))) (fun q => (bad q).card)
    univ_nonempty
  have hmin : Fintype.card I * t ^ Fintype.card V * (bad q).card ≤ ∑ q, (bad q).card := by
    have : Fintype.card I * t ^ Fintype.card V = (univ : Finset (I × (V → T))).card := by
      simp [t, Fintype.card_prod]
    rw [this, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun g _ => hq g (mem_univ g)
  have key : (bad q).card * (Fintype.card I * t ^ 2) ≤ S.card * p := by
    refine le_of_mul_le_mul_left (a := t ^ Fintype.card V) ?_ (pow_pos ht _)
    calc _ = Fintype.card I * t ^ Fintype.card V * (bad q).card * t ^ 2 := by ring
      _ ≤ (∑ q, (bad q).card) * t ^ 2 := by gcongr
      _ ≤ _ := hsum
      _ = _ := by ring
  calc nhf G K * (Fintype.card I * t ^ 2 : ℕ)
      ≤ ((bad q).card : ℕ∞) * (Fintype.card I * t ^ 2 : ℕ) := by gcongr; exact hbad q
    _ ≤ _ := by exact_mod_cast key

/-- The join of `q` copies of `H`. -/
def joinPow (H : SimpleGraph W) (q : ℕ) : SimpleGraph (W × Fin q) where
  Adj a b := a.2 ≠ b.2 ∨ H.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.imp Ne.symm fun h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h rfl) fun h => H.loopless.irrefl _ h⟩

/-- **Joins of copies.** `q·|G, H ∨ ⋯ ∨ H| ≤ |G,H|` for `q ≥ 1` copies of any graph `H`. -/
theorem nhf_joinPow {G : SimpleGraph V} {H : SimpleGraph W} [Nonempty W] {q : ℕ} (hq : 0 < q) :
    nhf G (joinPow H q) * (q : ℕ) ≤ nhf G H := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have h := nhf_mixed (G := G) (H := H) (K := joinPow H q) (I := Unit) (T := Fin q)
    (fun _ w c => (w, c)) (fun _ _ _ h _ _ => Or.inr h) q (fun a b => by
      have : ∀ s : Fin q, ∑ t, (if (joinPow H q).Adj (a, s) (b, t) then 0 else 1) ≤ 1 := by
        intro s
        calc _ ≤ ∑ t, (if s = t then 1 else 0) := by
              refine sum_le_sum fun t _ => ?_
              by_cases hst : s = t
              · simp only [hst, ite_true]; split_ifs <;> simp
              · simp [joinPow, hst]
          _ = 1 := by simp
      calc _ = ∑ s : Fin q, ∑ t, (if (joinPow H q).Adj (a, s) (b, t) then 0 else 1) := by simp
        _ ≤ ∑ _s : Fin q, 1 := sum_le_sum fun s _ => this s
        _ = q := by simp)
  simp only [Fintype.card_unit, Fintype.card_fin, one_mul] at h
  rw [sq, Nat.cast_mul, ← mul_assoc] at h
  exact (ENat.mul_le_mul_right_iff (by exact_mod_cast hq.ne') (ENat.natCast_ne_top q)).mp h

/-- **Theta bound.**  `M` lives on `V(K)`, vanishes on the edges of `K` and has entries at most `1`; `B` lives
on `V(H)`, has nonnegative diagonal and vanishes on distinct non-adjacent pairs; the measures `m a` have
completely adjacent supports along the edges of `H`.  If `c ≤ ⟨B, mᵀMm⟩` (hypothesis `hpos`, which semidefinite
duality supplies with `c = ϑ̄(H)/ϑ̄(K)`), then the average failure probability is at least `c`. -/
theorem theta_ratio [Fintype W] [Fintype X] {H : SimpleGraph W} {K : SimpleGraph X}
    [DecidableRel K.Adj] (M : X → X → ℝ) (B : W → W → ℝ) (m : W → X → ℝ) (c : ℝ)
    (hM0 : ∀ u v, K.Adj u v → M u v = 0) (hM1 : ∀ u v, M u v ≤ 1)
    (hBd : ∀ a, 0 ≤ B a a) (hB0 : ∀ a b, a ≠ b → ¬ H.Adj a b → B a b = 0)
    (hm : ∀ a u, 0 ≤ m a u) (hadj : ∀ a b, H.Adj a b → ∀ u v, m a u * m b v ≠ 0 → K.Adj u v)
    (hpos : c ≤ ∑ a, ∑ b, B a b * ∑ u, ∑ v, m a u * m b v * M u v) :
    c ≤ ∑ a, B a a * ∑ u, ∑ v, m a u * m a v * (if K.Adj u v then 0 else 1) := by
  classical
  refine hpos.trans (sum_le_sum fun a _ => ?_)
  rw [sum_eq_single a]
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) (hBd a)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hm a u) (hm a v))
    split_ifs with h
    · exact (hM0 u v h).le
    · exact hM1 u v
  · intro b _ hb
    by_cases h : H.Adj a b
    · have : ∑ u, ∑ v, m a u * m b v * M u v = 0 :=
        sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
          by_cases h0 : m a u * m b v = 0
          · rw [h0, zero_mul]
          · rw [hM0 u v (hadj a b h u v h0), mul_zero]
      rw [this, mul_zero]
    · rw [hB0 a b hb.symm h, zero_mul]
  · intro h; exact absurd (mem_univ a) h

omit [Fintype V] in
/-- **Interpolation between complete targets.** With `a = |A|`, `b = |B| ≥ 2`:
`b·|G,K_{a+1}| ≤ (b-2)·|G,K_a| + 2·|G,K_b|`.  For `a = r-1`, `b = r+1` this is
`(r+1)·|G,K_r| ≤ (r-1)·|G,K_{r-1}| + 2·|G,K_{r+1}|`; for `r = 3` it is convexity. -/
theorem nhf_interpolate {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph V} (hB : 2 ≤ Fintype.card B) {S₁ S₂ : Finset (Sym2 V)}
    (h₁ : Nonempty (G.deleteEdges ↑S₁ →g (⊤ : SimpleGraph A)))
    (h₂ : Nonempty (G.deleteEdges ↑S₂ →g (⊤ : SimpleGraph B))) :
    ∃ S : Finset (Sym2 V), Nonempty (G.deleteEdges ↑S →g (⊤ : SimpleGraph (Option A))) ∧
      Fintype.card B * S.card ≤ (Fintype.card B - 2) * S₁.card + 2 * S₂.card := by
  classical
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  let F : B → V → Option A := fun d v => if g v = d then none else some (f v)
  let bad : B → Finset (Sym2 V) := fun d =>
    (S₁ ∪ S₂).filter fun e => e ∈ G.edgeSet ∧ e.map (F d) ∉ (⊤ : SimpleGraph (Option A)).edgeSet
  have hf : ∀ {u v}, G.Adj u v → s(u, v) ∉ S₁ → f u ≠ f v := fun h hn =>
    (f.map_rel (by rw [deleteEdges_adj]; exact ⟨h, by simpa using hn⟩) : (⊤ : SimpleGraph A).Adj _ _)
  have hg : ∀ {u v}, G.Adj u v → s(u, v) ∉ S₂ → g u ≠ g v := fun h hn =>
    (g.map_rel (by rw [deleteEdges_adj]; exact ⟨h, by simpa using hn⟩) : (⊤ : SimpleGraph B).Adj _ _)
  have hbad : ∀ d, Nonempty (G.deleteEdges ↑(bad d) →g (⊤ : SimpleGraph (Option A))) := by
    intro d
    refine ⟨⟨F d, fun {u v} h => ?_⟩⟩
    rw [deleteEdges_adj] at h
    by_contra hn
    apply h.2
    simp only [bad, mem_coe, mem_filter, mem_union]
    refine ⟨?_, h.1, hn⟩
    by_contra hS
    rw [not_or] at hS
    apply hn
    have h1 := hf h.1 hS.1
    have h2 := hg h.1 hS.2
    simp only [F, top_adj]
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) h2
    · simp
    · simp
    · simpa using h1
  have hcount : ∀ e ∈ S₁ ∪ S₂, (∑ d, if e ∈ G.edgeSet ∧
      e.map (F d) ∉ (⊤ : SimpleGraph (Option A)).edgeSet then 1 else 0) ≤
      (if e ∈ S₁ then Fintype.card B - 2 else 0) + (if e ∈ S₂ then 2 else 0) := by
    intro e he
    rw [← card_filter]
    induction e using Sym2.ind with
    | _ u v =>
      by_cases hG : G.Adj u v
      swap
      · simp [hG]
      by_cases h2 : s(u, v) ∈ S₂
      · by_cases h1 : s(u, v) ∈ S₁
        · rw [ite_eq_left h1, ite_eq_left h2, Nat.sub_add_cancel hB, ← card_univ]
          exact card_le_card (subset_univ _)
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
          have h1' := hf hG h1
          calc _ ≤ ({g u} : Finset B).card := by
                refine card_le_card fun d hd => ?_
                have hd' := (mem_filter.mp hd).2.2
                rw [mem_singleton]
                by_contra hne
                apply hd'
                simp only [Sym2.map_mk, mem_edgeSet, F, top_adj]
                rw [ite_eq_right (Ne.symm hne)]
                split_ifs <;> simp [h1']
            _ ≤ 2 := by simp
      · have h1 : s(u, v) ∈ S₁ := (mem_union.mp he).resolve_right h2
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        have h2' := hg hG h2
        calc _ ≤ ((univ : Finset B) \ {g u, g v}).card := by
              refine card_le_card fun d hd => ?_
              have hd' := (mem_filter.mp hd).2.2
              simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
              rintro (rfl | rfl) <;> apply hd' <;>
                simp [F, h2', h2'.symm]
          _ = _ := by rw [card_sdiff_of_subset (subset_univ _), card_pair h2', card_univ]
  have hB0 : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d, -, hd⟩ := exists_min_image (univ : Finset B) (fun d => (bad d).card) univ_nonempty
  refine ⟨bad d, hbad d, ?_⟩
  calc Fintype.card B * (bad d).card ≤ ∑ d, (bad d).card := by
        rw [← card_univ, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun x _ => hd x (mem_univ x)
    _ ≤ ∑ e ∈ S₁ ∪ S₂, ((if e ∈ S₁ then Fintype.card B - 2 else 0) + (if e ∈ S₂ then 2 else 0)) := by
        simp only [bad, card_filter]
        rw [sum_comm]
        exact sum_le_sum hcount
    _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul,
          smul_eq_mul, mul_comm, mul_comm _ 2]
        congr 3 <;> ext e <;> simp +contextual

end NonHom
