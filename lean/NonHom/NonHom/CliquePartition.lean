import NonHom.Cartesian
import NonHom.TriEquitable

/-!
# Clique partitions and line graphs of arbitrary graphs

* `clique_packing_lower`: if cliques `K_{s i} → G` put total load at most one on every edge and
  `H` is `K_{r+1}`-free, then `|G,H| ≥ ∑ i, (C(s i,2) - t(s i,r))`.
* `line_lower_irregular`: for **every** graph `G`, `|L(G),H| ≥ ∑ v, (C(d_v,2) - t(d_v,r))`.
* `nhf_line_equitable`: equality for every `H` of clique number `r` when `G` has an equitable
  `r`-edge-colouring (every colour occurs `⌊d_v/r⌋` or `⌊d_v/r⌋+1` times at every vertex).
  Such colourings exist for bipartite `G` (de Werra) and when `r ∤ d_v` for all `v`
  (Hilton–de Werra); these existence theorems are cited, not formalized.
-/

open SimpleGraph Finset

namespace NonHom

variable {V W : Type*}

/-- Lower half of the clique-number theorem: only `K_{r+1}`-freeness is used. -/
theorem le_nhf_top_cliqueFree (n r : ℕ) {H : SimpleGraph W} (hcf : H.CliqueFree (r + 1)) :
    ((n.choose 2 - turanNumber n r : ℕ) : ℕ∞) ≤ nhf (⊤ : SimpleGraph (Fin n)) H := by
  classical
  apply le_nhf
  intro S ⟨f⟩
  have hle := (cliqueFree_of_hom f hcf).card_edgeFinset_le
  rw [Fintype.card_fin] at hle
  have hE : ((⊤ : SimpleGraph (Fin n)).deleteEdges ↑S).edgeFinset =
      (⊤ : SimpleGraph (Fin n)).edgeFinset \ S := edgeFinset_deleteEdges S
  rw [hE] at hle
  have := card_le_card_sdiff_add_card (s := (⊤ : SimpleGraph (Fin n)).edgeFinset) (t := S)
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at this
  norm_cast
  omega

/-- **Clique-packing bound.** -/
theorem clique_packing_lower [DecidableEq V] {G : SimpleGraph V} {ι : Type*} [Fintype ι]
    (s : ι → ℕ) (φ : ∀ i, (⊤ : SimpleGraph (Fin (s i))) →g G)
    (hφ : ∀ e : Sym2 V, ∑ i, load (φ i) e ≤ 1) {r : ℕ} {H : SimpleGraph W}
    (hcf : H.CliqueFree (r + 1)) :
    ((∑ i, ((s i).choose 2 - turanNumber (s i) r) : ℕ) : ℕ∞) ≤ nhf G H := by
  have h := packing_bound (H := H) φ (fun _ => 1) 1 one_pos (by simpa using hφ)
  simp only [Nat.cast_one, one_mul] at h
  refine le_trans ?_ h
  push_cast
  exact sum_le_sum fun i _ => le_nhf_top_cliqueFree (s i) r hcf

section line

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_At_degree (v : V) : Fintype.card (At G v) = G.degree v := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  rw [← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun e => ⟨e.1.1, by simp [e.2, mem_edgeFinset.mpr e.1.2]⟩
      invFun := fun e => ⟨⟨e.1, mem_edgeFinset.mp (mem_filter.mp e.2).1⟩, (mem_filter.mp e.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sum_dcol_at {r d : ℕ} (c : G.edgeSet → Fin r) (v : V) (hd : Fintype.card (At G v) = d) :
    ∑ i, dcol c v i = d := by
  classical
  have := card_eq_sum_card_fiberwise (f := fun e : At G v => c e.1) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_univ, hd] at this
  rw [this]; rfl

/-- Monochromatic pairs at `v` number `∑_i C(d_i, 2)`. -/
theorem card_mono_at {d r : ℕ} (c : G.edgeSet → Fin r) (v : V) (hd : Fintype.card (At G v) = d)
    [Fintype ((⊤ : SimpleGraph (At G v)) \ (⊤ : SimpleGraph (Fin r)).comap (fun e => c e.1)).edgeSet] :
    ((⊤ : SimpleGraph (At G v)) \ (⊤ : SimpleGraph (Fin r)).comap (fun e => c e.1)).edgeFinset.card =
      ∑ i, (dcol c v i).choose 2 := by
  classical
  let Dv : SimpleGraph (At G v) := (⊤ : SimpleGraph (Fin r)).comap (fun e => c e.1)
  have hD : 2 * Dv.edgeFinset.card = ∑ i, dcol c v i * (d - dcol c v i) := by
    rw [two_mul_card_edgeFinset]
    have := card_diff_pairs_r (fun e : At G v => c e.1)
    rw [hd] at this
    have e : (univ.filter fun p : At G v × At G v => Dv.Adj p.1 p.2) =
        univ.filter fun p : At G v × At G v => c p.1.1 ≠ c p.2.1 := by
      ext p; simp [Dv]
    rw [e, this]; rfl
  have hsd : ((⊤ : SimpleGraph (At G v)) \ Dv).edgeFinset =
      (⊤ : SimpleGraph (At G v)).edgeFinset \ Dv.edgeFinset := by
    ext z
    rw [mem_edgeFinset, mem_sdiff, mem_edgeFinset, mem_edgeFinset]
    simp only [edgeSet_sdiff, Set.mem_sdiff]
  have hle : Dv.edgeFinset.card ≤ (⊤ : SimpleGraph (At G v)).edgeFinset.card :=
    card_le_card (edgeFinset_mono le_top)
  show (((⊤ : SimpleGraph (At G v)) \ Dv).edgeFinset).card = _
  rw [hsd, card_sdiff_of_subset (edgeFinset_mono le_top)]
  rw [card_edgeFinset_top_eq_card_choose_two, hd] at hle ⊢
  have hsum := sum_dcol_at c v hd
  -- `2 C(d,2) - ∑ d_i (d - d_i) = 2 ∑ C(d_i,2)`
  have key : 2 * d.choose 2 = ∑ i, dcol c v i * (d - dcol c v i) + 2 * ∑ i, (dcol c v i).choose 2 := by
    have hz : (2 * d.choose 2 : ℤ) = ∑ i, ((dcol c v i : ℤ) * (d - dcol c v i)) +
        2 * ∑ i, ((dcol c v i).choose 2 : ℤ) := by
      have h2 : ∀ x : ℕ, (2 * x.choose 2 : ℤ) = x * (x - 1) := by
        intro x
        have hn : 2 * x.choose 2 = x * (x - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · simp
        · have : ((2 * x.choose 2 : ℕ) : ℤ) = ((x * (x - 1) : ℕ) : ℤ) := by rw [hn]
          push_cast [Nat.cast_sub hx] at this; linarith
      rw [h2, mul_sum, sum_congr rfl (fun i _ => h2 (dcol c v i)), ← sum_add_distrib]
      have hs : (∑ i, (dcol c v i : ℤ)) = d := by exact_mod_cast hsum
      have : ∑ i, ((dcol c v i : ℤ) * (d - dcol c v i) + dcol c v i * (dcol c v i - 1)) =
          (d : ℤ) * ∑ i, (dcol c v i : ℤ) - ∑ i, (dcol c v i : ℤ) := by
        rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
      rw [this, hs]; ring
    have hle' : ∀ i, dcol c v i ≤ d := fun i => by
      rw [← hsum]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have : (∑ i, (dcol c v i * (d - dcol c v i) : ℕ) : ℤ) = ∑ i, ((dcol c v i : ℤ) * (d - dcol c v i)) := by
      push_cast; apply sum_congr rfl; intro i _; rw [Nat.cast_sub (hle' i)]
    have hz' : ((2 * d.choose 2 : ℕ) : ℤ) =
        ((∑ i, dcol c v i * (d - dcol c v i) + 2 * ∑ i, (dcol c v i).choose 2 : ℕ) : ℤ) := by
      push_cast; rw [← this] at hz; push_cast at hz ⊢; linarith
    exact_mod_cast hz'
  omega


/-- **Line graphs of arbitrary graphs: lower bound.** -/
theorem line_lower_irregular {r : ℕ} {H : SimpleGraph W} [DecidableEq W]
    (hH : H.CliqueFree (r + 1)) :
    ((∑ v, ((G.degree v).choose 2 - turanNumber (G.degree v) r) : ℕ) : ℕ∞) ≤ nhf G.lineGraph H := by
  classical
  apply le_nhf
  intro S ⟨g⟩
  set K := G.lineGraph.deleteEdges ↑S
  have hK : K.CliqueFree (r + 1) := cliqueFree_of_hom g hH
  -- the kept part of each clique
  let Kv : ∀ v, SimpleGraph (At G v) := fun v => K.comap (fun e => e.1)
  have hKv : ∀ v, (Kv v).CliqueFree (r + 1) := fun v =>
    cliqueFree_of_hom (⟨fun e => e.1, fun h => h⟩ : Kv v →g K) hK
  let D : ∀ v, Finset (Sym2 (At G v)) := fun v =>
    (⊤ : SimpleGraph (At G v)).edgeFinset \ (Kv v).edgeFinset
  have hD : ∀ v, (G.degree v).choose 2 - turanNumber (G.degree v) r ≤ (D v).card := by
    intro v
    have h1 := (hKv v).card_edgeFinset_le
    rw [card_At_degree v] at h1
    have h1' : (Kv v).edgeFinset.card ≤ turanNumber (G.degree v) r := by convert h1
    have h2 : (D v).card = (⊤ : SimpleGraph (At G v)).edgeFinset.card - (Kv v).edgeFinset.card :=
      card_sdiff_of_subset (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two, card_At_degree v] at h2
    omega
  let ι : ∀ v, Sym2 (At G v) → Sym2 G.edgeSet := fun v => Sym2.map Subtype.val
  have hιinj : ∀ v, Function.Injective (ι v) := fun v => Sym2.map.injective Subtype.val_injective
  -- images lie in `S`
  have hsub : ∀ v, (D v).image (ι v) ⊆ S := by
    intro v z hz
    obtain ⟨z, hzD, rfl⟩ := mem_image.mp hz
    simp only [D, mem_sdiff, mem_edgeFinset] at hzD
    obtain ⟨htop, hnot⟩ := hzD
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := htop
      by_contra hS
      apply hnot
      show K.Adj a.1 b.1
      rw [deleteEdges_adj, lineGraph_adj_iff_exists]
      exact ⟨⟨fun h => hab (Subtype.ext h), v, a.2, b.2⟩, hS⟩
  -- images for different vertices are disjoint
  have hdisj : ∀ v ∈ (univ : Finset V), ∀ w ∈ (univ : Finset V), v ≠ w →
      Disjoint ((D v).image (ι v)) ((D w).image (ι w)) := by
    intro v _ w _ hvw
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hz
    obtain ⟨z₂, -, hz₂⟩ := mem_image.mp hz'
    simp only [D, mem_sdiff, mem_edgeFinset] at hz₁
    induction z₁ using Sym2.ind with
    | _ a b =>
      induction z₂ using Sym2.ind with
      | _ a' b' =>
        have hab : a ≠ b := hz₁.1
        simp only [ι, Sym2.map_mk, Sym2.eq_iff] at hz₂
        have hw : w ∈ (a.1 : Sym2 V) ∧ w ∈ (b.1 : Sym2 V) := by
          rcases hz₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ a'.2, h2 ▸ b'.2⟩
          · exact ⟨h2 ▸ b'.2, h1 ▸ a'.2⟩
        have e1 := (Sym2.mem_and_mem_iff hvw).mp ⟨a.2, hw.1⟩
        have e2 := (Sym2.mem_and_mem_iff hvw).mp ⟨b.2, hw.2⟩
        exact hab (Subtype.ext (Subtype.ext (e1.trans e2.symm)))
  have hbig : (univ.biUnion fun v => (D v).image (ι v)) ⊆ S := biUnion_subset.mpr fun v _ => hsub v
  have hcard := card_le_card hbig
  rw [card_biUnion hdisj] at hcard
  have : ∑ v : V, ((G.degree v).choose 2 - turanNumber (G.degree v) r) ≤ ∑ v : V, ((D v).image (ι v)).card := by
    apply sum_le_sum; intro v _
    rw [card_image_of_injective _ (hιinj v)]; exact hD v
  exact_mod_cast this.trans hcard

/-- **Line graphs of arbitrary graphs: exact value from an equitable edge colouring.** -/
theorem nhf_line_equitable {r : ℕ} (hr : 0 < r) (c : G.edgeSet → Fin r)
    (hc : ∀ v i, G.degree v / r ≤ dcol c v i ∧ dcol c v i ≤ G.degree v / r + 1)
    {H : SimpleGraph W} [DecidableEq W] (hcf : H.CliqueFree (r + 1))
    (hK : (⊤ : SimpleGraph (Fin r)) →g H) :
    nhf G.lineGraph H =
      ((∑ v, ((G.degree v).choose 2 - turanNumber (G.degree v) r) : ℕ) : ℕ∞) := by
  classical
  apply le_antisymm _ (line_lower_irregular hcf)
  refine (nhf_le_of_hom_target hK).trans ((line_upper_r (d := 0) c).trans ?_)
  norm_cast
  apply le_of_eq
  apply sum_congr rfl
  intro v _
  rw [card_mono_at c v (card_At_degree v)]
  have hcv := hc v
  have hsum := sum_dcol_at c v (card_At_degree v)
  generalize G.degree v = d at hcv hsum ⊢
  have h1 := sum_choose_near _ hcv
  rw [hsum] at h1
  have hs : d % r < r := Nat.mod_lt _ hr
  have h2 := turan_add_eq r (d % r) hs (d / r)
  have hd : d / r * r + d % r = d := by rw [mul_comm]; exact Nat.div_add_mod d r
  rw [hd] at h2
  generalize d / r = q at *
  generalize d % r = t at *
  have h3 : q * d = r * (q * q) + q * t := by rw [← hd]; ring
  omega

end line

end NonHom
