import NonHom.OpenProblems
import NonHom.Generalize

/-!
# The quantitative Hedetniemi bound is attained when `H` is arc-transitive

**Theorem** (`nhf_tensor_arcTransitive`). Let `H` be arc-transitive with an edge and suppose
`G → H`. Then for every `K` with a vertex, `|G × H, K| = 2|E(H)| · |G, K|`.

Proof: every homomorphism `f : G → H` gives a copy `v ↦ (v, f v)` of `G` inside `G × H`, which
must lose at least `|G,K|` edges. By arc-transitivity each edge of `G × H` lies in exactly
`|Hom(G,H)| / (2|E(H)|)` of these copies; double counting gives the lower bound. The upper bound
is `hedetniemi_bound`.
-/

open SimpleGraph Finset

namespace NonHom

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- `H` is arc-transitive: any arc can be moved to any other by an automorphism. -/
def ArcTransitive (H : SimpleGraph W) : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj c d → ∃ σ : H ≃g H, σ a = c ∧ σ b = d

/-- The homomorphisms `G → H`, as functions. -/
def homs (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] :
    Finset (V → W) :=
  univ.filter fun f => ∀ a b, G.Adj a b → H.Adj (f a) (f b)

/-- Homomorphisms sending `(v, v')` to `(w, w')`. -/
def homsAt (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (v v' : V) (w w' : W) : Finset (V → W) :=
  (homs G H).filter fun f => f v = w ∧ f v' = w'

theorem card_homsAt_eq (hH : ArcTransitive H) (v v' : V) {a b c d : W} (hab : H.Adj a b)
    (hcd : H.Adj c d) : (homsAt G H v v' a b).card = (homsAt G H v v' c d).card := by
  obtain ⟨σ, h1, h2⟩ := hH a b c d hab hcd
  apply le_antisymm
  · apply card_le_card_of_injOn (fun f => σ ∘ f)
    · intro f hf
      simp only [homsAt, homs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      exact ⟨fun x y hxy => σ.map_adj_iff.mpr (hf.1 x y hxy), by simp [hf.2.1, h1],
        by simp [hf.2.2, h2]⟩
    · intro f _ g _ h
      funext x; exact σ.injective (congrFun h x)
  · apply card_le_card_of_injOn (fun f => σ.symm ∘ f)
    · intro f hf
      simp only [homsAt, homs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨fun x y hxy => σ.symm.map_adj_iff.mpr (hf.1 x y hxy), ?_, ?_⟩
      · simp [hf.2.1, ← h1]
      · simp [hf.2.2, ← h2]
    · intro f _ g _ h
      funext x; exact σ.symm.injective (congrFun h x)

omit [DecidableEq W] in
/-- The ordered adjacent pairs of `H` number `2|E(H)|`. -/
theorem card_adjPairs : ((univ : Finset (W × W)).filter fun p => H.Adj p.1 p.2).card =
    2 * H.edgeFinset.card := by
  rw [← dart_card_eq_twice_card_edges, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun d => ⟨d.toProd, d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Arc-transitivity: `2|E(H)| · #{f : f v = w, f v' = w'} = |Hom(G,H)|` for every arc. -/
theorem two_mul_card_homsAt (hH : ArcTransitive H) {v v' : V} (hv : G.Adj v v') {w w' : W}
    (hw : H.Adj w w') :
    2 * H.edgeFinset.card * (homsAt G H v v' w w').card = (homs G H).card := by
  have hfib : (homs G H).card = ∑ p ∈ (univ : Finset (W × W)).filter (fun p => H.Adj p.1 p.2),
      ((homs G H).filter fun f => (f v, f v') = p).card := by
    apply card_eq_sum_card_fiberwise
    intro f hf
    simp only [homs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simpa using hf v v' hv
  rw [hfib, ← card_adjPairs, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp
  rw [card_homsAt_eq hH v v' hw hp]
  congr 1

/-- The graph of `f` as a map `V → V × W`. -/
def grph (f : V → W) : V → V × W := fun v => (v, f v)

/-- The edges of the copy of `G` given by `f`. -/
def copyEdges (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → W) : Finset (Sym2 (V × W)) :=
  G.edgeFinset.image (Sym2.map (grph f))

theorem mem_copyEdges_iff {f : V → W} (_hf : f ∈ homs G H) {p q : V × W}
    (hpq : (tensor G H).Adj p q) : s(p, q) ∈ copyEdges G f ↔ f p.1 = p.2 ∧ f q.1 = q.2 := by
  constructor
  · intro h
    simp only [copyEdges, mem_image, mem_edgeFinset] at h
    obtain ⟨e, _, he⟩ := h
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, grph, Sym2.eq_iff, Prod.ext_iff] at he
      rcases he with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
      · subst h1 h3; exact ⟨h2, h4⟩
      · subst h1 h3; exact ⟨h4, h2⟩
  · rintro ⟨h1, h2⟩
    simp only [copyEdges, mem_image, mem_edgeFinset]
    refine ⟨s(p.1, q.1), hpq.1, ?_⟩
    simp [grph, h1, h2]

theorem not_mem_copyEdges {f : V → W} (hf : f ∈ homs G H) {p q : V × W}
    (hpq : ¬ (tensor G H).Adj p q) : s(p, q) ∉ copyEdges G f := by
  intro h
  simp only [copyEdges, mem_image, mem_edgeFinset] at h
  obtain ⟨e, he, heq⟩ := h
  simp only [homs, mem_filter, mem_univ, true_and] at hf
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, grph, Sym2.eq_iff] at heq
    apply hpq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2; exact ⟨he, hf a b he⟩
    · subst h1 h2; exact ⟨he.symm, hf b a he.symm⟩

/-- Each edge of `G × H` lies in at most `|Hom|/(2|E(H)|)` copies. -/
theorem two_mul_card_copies_le (hH : ArcTransitive H) (s : Sym2 (V × W)) :
    2 * H.edgeFinset.card * ((homs G H).filter fun f => s ∈ copyEdges G f).card ≤
      (homs G H).card := by
  induction s using Sym2.ind with
  | _ p q =>
    by_cases hpq : (tensor G H).Adj p q
    · have : ((homs G H).filter fun f => s(p, q) ∈ copyEdges G f) = homsAt G H p.1 q.1 p.2 q.2 := by
        ext f
        simp only [mem_filter, homsAt]
        constructor
        · rintro ⟨hf, h⟩; exact ⟨hf, (mem_copyEdges_iff hf hpq).mp h⟩
        · rintro ⟨hf, h⟩; exact ⟨hf, (mem_copyEdges_iff hf hpq).mpr h⟩
      rw [this, two_mul_card_homsAt hH hpq.1 hpq.2]
    · have : ((homs G H).filter fun f => s(p, q) ∈ copyEdges G f) = ∅ := by
        ext f
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hf => not_mem_copyEdges hf hpq
      simp [this]

variable {K : SimpleGraph X}

/-- Each copy loses at least `|G,K|` edges. -/
theorem nhf_le_card_inter {f : V → W} (hf : f ∈ homs G H) (S : Finset (Sym2 (V × W)))
    (ψ : (tensor G H).deleteEdges ↑S →g K) : nhf G K ≤ ((copyEdges G f ∩ S).card : ℕ∞) := by
  simp only [homs, mem_filter, mem_univ, true_and] at hf
  let T : Finset (Sym2 V) := G.edgeFinset.filter fun e => e.map (grph f) ∈ S
  have hT : T.card = (copyEdges G f ∩ S).card := by
    rw [← card_image_of_injective _ (Sym2.map.injective (f := grph f) (fun a b h => congrArg Prod.fst h))]
    congr 1
    ext s
    simp only [T, copyEdges, mem_image, mem_filter, mem_inter, mem_edgeFinset]
    constructor
    · rintro ⟨e, ⟨he, hS⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, hS⟩
    · rintro ⟨⟨e, he, rfl⟩, hS⟩; exact ⟨e, ⟨he, hS⟩, rfl⟩
  rw [← hT]
  refine nhf_le_card T ⟨⟨fun v => ψ (grph f v), fun {a b} hab => ?_⟩⟩
  rw [deleteEdges_adj] at hab
  apply ψ.map_adj
  rw [deleteEdges_adj]
  refine ⟨⟨hab.1, hf a b hab.1⟩, fun h => hab.2 ?_⟩
  simp only [T, coe_filter, mem_edgeFinset, Set.mem_ofPred_eq]
  exact ⟨hab.1, by simpa [grph] using h⟩

/-- **Theorem.** If `H` is arc-transitive with an edge and `G → H`, then
`|G × H, K| = 2|E(H)|·|G,K|` for every `K` with a vertex. -/
theorem nhf_tensor_arcTransitive [Nonempty X] (hH : ArcTransitive H) (φ : G →g H) :
    nhf (tensor G H) K = ((2 * H.edgeFinset.card : ℕ) : ℕ∞) * nhf G K := by
  refine le_antisymm (hedetniemi_bound.1) ?_
  have hφ : (φ : V → W) ∈ homs G H := by
    simp only [homs, mem_filter, mem_univ, true_and]; exact fun a b h => φ.map_adj h
  have hpos : 0 < (homs G H).card := card_pos.mpr ⟨_, hφ⟩
  apply le_nhf
  intro S ⟨ψ⟩
  -- `nhf G K` is finite
  have hfin : nhf G K ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (nhf_le_card_inter hφ S ψ)
  obtain ⟨n0, hn0⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn0]
  have hle : ∀ f ∈ homs G H, n0 ≤ (copyEdges G f ∩ S).card := fun f hf => by
    have := nhf_le_card_inter hf S ψ; rw [← hn0] at this; exact_mod_cast this
  -- double counting
  have hsum : ∑ f ∈ homs G H, (copyEdges G f ∩ S).card =
      ∑ s ∈ S, ((homs G H).filter fun f => s ∈ copyEdges G f).card := by
    simp only [card_eq_sum_ones]
    rw [Finset.sum_comm' (t' := S) (s' := fun s => (homs G H).filter fun f => s ∈ copyEdges G f)]
    intro f s; simp only [mem_filter, mem_inter]; tauto
  have h1 : (homs G H).card * n0 ≤ ∑ f ∈ homs G H, (copyEdges G f ∩ S).card := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hle
  have h2 : 2 * H.edgeFinset.card * ∑ s ∈ S, ((homs G H).filter fun f => s ∈ copyEdges G f).card
      ≤ S.card * (homs G H).card := by
    rw [mul_sum, card_eq_sum_ones S, sum_mul]
    exact sum_le_sum fun s _ => by simpa using two_mul_card_copies_le hH s
  have key : (homs G H).card * (2 * H.edgeFinset.card * n0) ≤ (homs G H).card * S.card := by
    calc (homs G H).card * (2 * H.edgeFinset.card * n0)
        = 2 * H.edgeFinset.card * ((homs G H).card * n0) := by ring
      _ ≤ 2 * H.edgeFinset.card * ∑ f ∈ homs G H, (copyEdges G f ∩ S).card := by gcongr
      _ ≤ S.card * (homs G H).card := by rw [hsum]; exact h2
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left key hpos
  exact_mod_cast this

/-- Complete graphs are arc-transitive. -/
theorem arcTransitive_top (b : ℕ) : ArcTransitive (⊤ : SimpleGraph (Fin b)) := by
  intro a x c d hax hcd
  let τ := Equiv.swap a c
  refine ⟨⟨(Equiv.swap a c).trans (Equiv.swap (τ x) d), by simp⟩, ?_, ?_⟩
  · have h1 : τ x ≠ c := by
      intro h; apply hax.ne; exact τ.injective (by simp [τ] at h ⊢; simp [h])
    have h2 : d ≠ c := hcd.ne.symm
    simp only [RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm
  · simp [τ]

/-- **Corollary.** For `n ≤ b` and every `H` of clique number `k ≥ 1`,
`|K_n × K_b, H| = b(b-1)·(C(n,2) - t(n,k))`. -/
theorem nhf_tensor_top_top {n b k : ℕ} (hnb : n ≤ b) (hk : 0 < k) {W' : Type*} [DecidableEq W']
    {H' : SimpleGraph W'} (hcf : H'.CliqueFree (k + 1)) (hK : (⊤ : SimpleGraph (Fin k)) →g H') :
    nhf (tensor (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin b))) H' =
      ((2 * b.choose 2 * (n.choose 2 - turanNumber n k) : ℕ) : ℕ∞) := by
  have : Nonempty W' := ⟨hK ⟨0, hk⟩⟩
  have φ : (⊤ : SimpleGraph (Fin n)) →g (⊤ : SimpleGraph (Fin b)) :=
    ⟨Fin.castLE hnb, fun {x y} h => by simpa [Fin.ext_iff] using h⟩
  rw [nhf_tensor_arcTransitive (arcTransitive_top b) φ, nhf_top_clique n k hk hcf hK,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  push_cast; ring

end NonHom
