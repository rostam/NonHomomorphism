import NonHom.NHF

/-!
# A metric on homomorphism classes (Section `sec:weighted`, subsection on the ratio metric)

For finite graphs `G`, `H` and a weighting `w` of the edges of `G`, a map `f : V(G) → V(H)`
*keeps* the edges of `G` that it sends to edges of `H`.

* `Keeps G H c`: for every non-negative weighting of `E(G)` some map keeps at least the fraction
  `c` of the total weight.
* `sep G H`: the largest such `c` in `[0,1]`.  In the paper this is `1 - ρ(G,H)`.
* `Keeps.comp`, `sep_mul_le`: `sep G H * sep H K ≤ sep G K` (Theorem `thm:ratio` (2)).
* `sep_eq_one_iff`: `sep G H = 1 ↔ G → H` (Theorem `thm:ratio` (1)).
* `rdist G H = 1 - sep G H * sep H G` is symmetric, vanishes exactly on homomorphically
  equivalent pairs and satisfies the triangle inequality (Theorem `thm:ratio_metric`).
* `exists_deleteEdges_of_keeps`, `sep_mul_card_add_nhf_le`: the unit weighting gives
  `sep G H · |E(G)| + |G,H| ≤ |E(G)|`.
-/

open SimpleGraph Finset

namespace NonHom

open Classical

variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]

/-- Total weight of the edges of `G`. -/
noncomputable def totalWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e

/-- Weight of the edges of `G` that the map `f` sends to edges of `H`. -/
noncomputable def keptWeight (G : SimpleGraph V) (H : SimpleGraph W) (w : Sym2 V → ℝ)
    (f : V → W) : ℝ :=
  ∑ e ∈ G.edgeFinset.filter (fun e => e.map f ∈ H.edgeFinset), w e

/-- Every non-negative weighting of `E(G)` has a map to `H` keeping the fraction `c`. -/
def Keeps (G : SimpleGraph V) (H : SimpleGraph W) (c : ℝ) : Prop :=
  ∀ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) → ∃ f : V → W, c * totalWeight G w ≤ keptWeight G H w f

/-- A product of two reals in `[0,1]` is at most one. -/
theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

section basic

variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

theorem totalWeight_nonneg {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) : 0 ≤ totalWeight G w :=
  sum_nonneg fun e _ => hw e

theorem keptWeight_nonneg {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (f : V → W) :
    0 ≤ keptWeight G H w f :=
  sum_nonneg fun e _ => hw e

theorem keptWeight_le_totalWeight {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (f : V → W) :
    keptWeight G H w f ≤ totalWeight G w :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hw e

omit [Fintype W] in
/-- Pushing a weighting forward along `f` and summing over `T` is summing over `f⁻¹(T)`. -/
theorem sum_push (G : SimpleGraph V) (f : V → W) (w : Sym2 V → ℝ) (T : Finset (Sym2 W)) :
    ∑ e' ∈ T, ∑ e ∈ G.edgeFinset.filter (fun e => e.map f = e'), w e =
      ∑ e ∈ G.edgeFinset.filter (fun e => e.map f ∈ T), w e := by
  have h := sum_fiberwise_of_maps_to (s := G.edgeFinset.filter (fun e => e.map f ∈ T)) (t := T)
    (g := fun e => Sym2.map f e) (fun e he => (mem_filter.mp he).2) w
  rw [← h]
  refine sum_congr rfl fun e' he' => sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact he'⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

/-- A smaller fraction is also kept. -/
theorem Keeps.mono {c c' : ℝ} (h : Keeps G H c) (hcc : c' ≤ c) : Keeps G H c' := by
  intro w hw
  obtain ⟨f, hf⟩ := h w hw
  exact ⟨f, (mul_le_mul_of_nonneg_right hcc (totalWeight_nonneg hw)).trans hf⟩

/-- **Composition.**  If `G` keeps `c` into `H` and `H` keeps `c'` into `K`, then `G` keeps
`c * c'` into `K`. -/
theorem Keeps.comp {c c' : ℝ} (h : Keeps G H c) (h' : Keeps H K c') (hc' : 0 ≤ c') :
    Keeps G K (c * c') := by
  intro w hw
  obtain ⟨f, hf⟩ := h w hw
  obtain ⟨g, hg⟩ := h' (fun e' => ∑ e ∈ G.edgeFinset.filter (fun e => e.map f = e'), w e)
    (fun e' => sum_nonneg fun e _ => hw e)
  refine ⟨g ∘ f, ?_⟩
  have h1 : totalWeight H (fun e' => ∑ e ∈ G.edgeFinset.filter (fun e => e.map f = e'), w e) =
      keptWeight G H w f := sum_push G f w H.edgeFinset
  have h2 : keptWeight H K (fun e' => ∑ e ∈ G.edgeFinset.filter (fun e => e.map f = e'), w e) g ≤
      keptWeight G K w (g ∘ f) := by
    unfold keptWeight
    rw [sum_push G f w]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hw e
    intro e he
    simp only [mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    have : Sym2.map (g ∘ f) e = Sym2.map g (Sym2.map f e) := by rw [Sym2.map_map]
    rw [this]
    exact he.2.2
  calc c * c' * totalWeight G w = c' * (c * totalWeight G w) := by ring
    _ ≤ c' * keptWeight G H w f := mul_le_mul_of_nonneg_left hf hc'
    _ = c' * totalWeight H _ := by rw [h1]
    _ ≤ keptWeight H K _ g := hg
    _ ≤ keptWeight G K w (g ∘ f) := h2

/-- A homomorphism keeps everything. -/
theorem keeps_one_of_hom (f : G →g H) : Keeps G H 1 := by
  intro w _
  refine ⟨f, ?_⟩
  rw [one_mul]
  unfold totalWeight keptWeight
  refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
  ext e
  simp only [mem_filter, mem_edgeFinset, iff_self_and]
  exact fun he => f.map_mem_edgeSet he

/-- With unit weights, a kept fraction `c` gives a deletion set: `G - S → H` and
`c·|E(G)| ≤ |E(G)| - |S|`. -/
theorem exists_deleteEdges_of_keeps {c : ℝ} (h : Keeps G H c) :
    ∃ S : Finset (Sym2 V), Nonempty (G.deleteEdges ↑S →g H) ∧
      c * G.edgeFinset.card + S.card ≤ G.edgeFinset.card := by
  obtain ⟨f, hf⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨G.edgeFinset.filter (fun e => ¬ e.map f ∈ H.edgeFinset), ⟨⟨f, ?_⟩⟩, ?_⟩
  · intro u v huv
    rw [deleteEdges_adj] at huv
    by_contra hcon
    apply huv.2
    simp only [coe_filter, Set.mem_ofPred_eq, mem_edgeFinset, mem_edgeSet]
    exact ⟨huv.1, by simpa using hcon⟩
  · have hsplit := card_filter_add_card_filter_not (s := G.edgeFinset)
      (fun e => e.map f ∈ H.edgeFinset)
    simp only [totalWeight, keptWeight, sum_const, nsmul_eq_mul, mul_one] at hf
    have : ((G.edgeFinset.filter (fun e => e.map f ∈ H.edgeFinset)).card : ℝ) +
        (G.edgeFinset.filter (fun e => ¬ e.map f ∈ H.edgeFinset)).card = G.edgeFinset.card := by
      exact_mod_cast hsplit
    linarith

end basic

/-- The kept fraction `s(G,H) = 1 - ρ(G,H)`: the largest `c ∈ [0,1]` such that every weighting
of `E(G)` has a map to `H` keeping the fraction `c` of the weight. -/
noncomputable def sep (G : SimpleGraph V) (H : SimpleGraph W) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ c ≤ 1 ∧ Keeps G H c}

section sep

variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

theorem keeps_zero [Nonempty W] : Keeps G H 0 := by
  intro w hw
  exact ⟨fun _ => Classical.arbitrary W, by rw [zero_mul]; exact keptWeight_nonneg hw _⟩

theorem sepSet_bddAbove : BddAbove {c : ℝ | 0 ≤ c ∧ c ≤ 1 ∧ Keeps G H c} :=
  ⟨1, fun _ hc => hc.2.1⟩

theorem sep_le_one [Nonempty W] : sep G H ≤ 1 :=
  csSup_le ⟨0, le_rfl, zero_le_one, keeps_zero⟩ fun _ hc => hc.2.1

theorem sep_nonneg [Nonempty W] : 0 ≤ sep G H :=
  le_csSup sepSet_bddAbove ⟨le_rfl, zero_le_one, keeps_zero⟩

theorem le_sep [Nonempty W] {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (h : Keeps G H c) : c ≤ sep G H :=
  le_csSup sepSet_bddAbove ⟨h0, h1, h⟩

/-- The supremum is attained: `G` keeps the fraction `sep G H` into `H`. -/
theorem keeps_sep [Nonempty W] : Keeps G H (sep G H) := by
  intro w hw
  by_contra hcon
  push Not at hcon
  obtain ⟨f₀, hf₀⟩ := Finite.exists_max (fun f : V → W => keptWeight G H w f)
  have hlt := hcon f₀
  have htot : 0 < totalWeight G w := by
    rcases (totalWeight_nonneg (G := G) hw).eq_or_lt with h | h
    · rw [← h, mul_zero] at hlt
      exact absurd (keptWeight_nonneg hw f₀) (not_le.mpr hlt)
    · exact h
  have hdiv : keptWeight G H w f₀ / totalWeight G w < sep G H := by
    rw [div_lt_iff₀ htot]; exact hlt
  obtain ⟨c, hc, hcl⟩ := exists_lt_of_lt_csSup
    (⟨0, le_rfl, zero_le_one, keeps_zero⟩ : {c : ℝ | 0 ≤ c ∧ c ≤ 1 ∧ Keeps G H c}.Nonempty) hdiv
  obtain ⟨f, hf⟩ := hc.2.2 w hw
  have := hf.trans (hf₀ f)
  rw [div_lt_iff₀ htot] at hcl
  linarith

/-- **Theorem `thm:ratio` (2).**  `s(G,H)·s(H,K) ≤ s(G,K)`. -/
theorem sep_mul_le [Nonempty W] [Nonempty X] : sep G H * sep H K ≤ sep G K :=
  le_sep (mul_nonneg sep_nonneg sep_nonneg)
    (mul_le_one_aux sep_le_one sep_nonneg sep_le_one)
    (keeps_sep.comp keeps_sep sep_nonneg)

/-- **Theorem `thm:ratio` (1).**  `s(G,H) = 1` exactly when `G → H`. -/
theorem sep_eq_one_iff [Nonempty W] : sep G H = 1 ↔ Nonempty (G →g H) := by
  constructor
  · intro h
    have hk : Keeps G H 1 := h ▸ keeps_sep
    obtain ⟨S, ⟨f⟩, hS⟩ := exists_deleteEdges_of_keeps hk
    have hS0 : S.card = 0 := by
      have : (S.card : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (by positivity)
    have hSe : S = ∅ := card_eq_zero.mp hS0
    subst hSe
    exact ⟨by simpa [deleteEdges_empty] using f⟩
  · rintro ⟨f⟩
    exact le_antisymm sep_le_one (le_sep zero_le_one le_rfl (keeps_one_of_hom f))

/-- The unit weighting: `s(G,H)·|E(G)| + |G,H| ≤ |E(G)|`, that is `ρ(G,H) ≥ |G,H| / |E(G)|`. -/
theorem sep_mul_card_add_nhf_le [Nonempty W] :
    ∃ n : ℕ, nhf G H ≤ n ∧ sep G H * G.edgeFinset.card + n ≤ G.edgeFinset.card := by
  obtain ⟨S, hS, hle⟩ := exists_deleteEdges_of_keeps (keeps_sep (G := G) (H := H))
  exact ⟨S.card, nhf_le_card S hS, hle⟩

end sep

/-- The ratio distance `1 - s(G,H)·s(H,G)`. -/
noncomputable def rdist (G : SimpleGraph V) (H : SimpleGraph W) : ℝ :=
  1 - sep G H * sep H G

section rdist

theorem rdist_comm {G : SimpleGraph V} {H : SimpleGraph W} : rdist G H = rdist H G := by
  unfold rdist; rw [mul_comm]

variable [Nonempty V] [Nonempty W] [Nonempty X]
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

theorem rdist_nonneg : 0 ≤ rdist G H := by
  unfold rdist
  have := mul_le_one_aux (sep_le_one (G := G) (H := H)) sep_nonneg (sep_le_one (G := H) (H := G))
  linarith

theorem rdist_le_one : rdist G H ≤ 1 := by
  unfold rdist
  have := mul_nonneg (sep_nonneg (G := G) (H := H)) (sep_nonneg (G := H) (H := G))
  linarith

/-- **Theorem `thm:ratio_metric`**, separation: the distance is zero exactly for homomorphically
equivalent graphs. -/
theorem rdist_eq_zero_iff : rdist G H = 0 ↔ Nonempty (G →g H) ∧ Nonempty (H →g G) := by
  rw [← sep_eq_one_iff, ← sep_eq_one_iff]
  unfold rdist
  have a0 := sep_nonneg (G := G) (H := H)
  have a1 := sep_le_one (G := G) (H := H)
  have b0 := sep_nonneg (G := H) (H := G)
  have b1 := sep_le_one (G := H) (H := G)
  constructor
  · intro h
    have hab : sep G H * sep H G = 1 := by linarith
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; ring

theorem rdist_self : rdist G G = 0 :=
  rdist_eq_zero_iff.mpr ⟨⟨Hom.id⟩, ⟨Hom.id⟩⟩

/-- **Theorem `thm:ratio_metric`**, triangle inequality. -/
theorem rdist_triangle : rdist G K ≤ rdist G H + rdist H K := by
  unfold rdist
  have a0 := sep_nonneg (G := G) (H := H)
  have a1 := sep_le_one (G := G) (H := H)
  have a0' := sep_nonneg (G := H) (H := G)
  have a1' := sep_le_one (G := H) (H := G)
  have b0 := sep_nonneg (G := H) (H := K)
  have b1 := sep_le_one (G := H) (H := K)
  have b0' := sep_nonneg (G := K) (H := H)
  have b1' := sep_le_one (G := K) (H := H)
  have h1 : sep G H * sep H K ≤ sep G K := sep_mul_le
  have h2 : sep K H * sep H G ≤ sep K G := sep_mul_le
  set x := sep G H * sep H G with hx
  set y := sep H K * sep K H with hy
  have hx0 : 0 ≤ x := mul_nonneg a0 a0'
  have hx1 : x ≤ 1 := mul_le_one_aux a1 a0' a1'
  have hy0 : 0 ≤ y := mul_nonneg b0 b0'
  have hy1 : y ≤ 1 := mul_le_one_aux b1 b0' b1'
  have hxy : x * y ≤ sep G K * sep K G := by
    have := mul_le_mul h1 h2 (mul_nonneg b0' a0') (le_trans (mul_nonneg a0 b0) h1)
    calc x * y = (sep G H * sep H K) * (sep K H * sep H G) := by rw [hx, hy]; ring
      _ ≤ sep G K * sep K G := this
  nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

end rdist

end NonHom
