import NonHom.Defs

/-!
# Winding obstructions from surface embeddings

The input is purely combinatorial: an odd closed walk `W` and a family of closed "face" walks with
`2 [W] = ∑ [∂F]` in integral homology, expressed by testing against all antisymmetric functions.
In a non-bipartite quadrangulation of the projective plane, cutting along an odd cycle `W` gives a
disc whose boundary is `W` traversed twice, so the hypothesis holds with the faces oriented by the
disc.  That topological step is not formalised here.
-/

open SimpleGraph

namespace NonHom

variable {V X ι : Type*}

/-- Sum of `φ` over the darts of a walk. -/
def circ {G : SimpleGraph V} (φ : V → V → ℤ) {u v : V} (p : G.Walk u v) : ℤ :=
  (p.darts.map fun d => φ d.fst d.snd).sum

/-- `2 [W] = ∑ [∂F]`, tested on antisymmetric functions. -/
def TwiceBounds {G : SimpleGraph V} [Fintype ι] {w : V} (W : G.Walk w w) (b : ι → V)
    (F : ∀ i, G.Walk (b i) (b i)) : Prop :=
  ∀ φ : V → V → ℤ, (∀ u v, φ u v = -φ v u) → 2 * circ φ W = ∑ i, circ φ (F i)

lemma circ_nil {G : SimpleGraph V} (φ : V → V → ℤ) (u : V) :
    circ φ (Walk.nil : G.Walk u u) = 0 := by simp [circ]

lemma circ_cons {G : SimpleGraph V} (φ : V → V → ℤ) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : circ φ (Walk.cons h p) = φ u v + circ φ p := by simp [circ]

/-- If `φ` is odd on edges, `circ φ p` has the parity of the length. -/
lemma circ_parity {G : SimpleGraph V} {φ : V → V → ℤ} (hφ : ∀ u v, G.Adj u v → Odd (φ u v))
    {u v : V} (p : G.Walk u v) : Even (circ φ p - p.length) := by
  induction p with
  | nil => simp [circ_nil]
  | cons h p ih =>
    obtain ⟨a, ha⟩ := hφ _ _ h
    obtain ⟨b, hb⟩ := ih
    refine ⟨a + b, ?_⟩
    rw [circ_cons, Walk.length_cons]
    push_cast
    omega

lemma circ_abs_le {G : SimpleGraph V} {φ : V → V → ℤ} (hφ : ∀ u v, G.Adj u v → |φ u v| ≤ 1)
    {u v : V} (p : G.Walk u v) : |circ φ p| ≤ p.length := by
  induction p with
  | nil => simp [circ_nil]
  | cons h p ih =>
    rw [circ_cons, Walk.length_cons]
    have h1 := hφ _ _ h
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

lemma circ_cast {G : SimpleGraph V} {m : ℕ} {c : V → ZMod m} {φ : V → V → ℤ}
    (hφ : ∀ u v, G.Adj u v → (φ u v : ZMod m) = c v - c u) {u v : V} (p : G.Walk u v) :
    (circ φ p : ZMod m) = c v - c u := by
  induction p with
  | nil => simp [circ_nil]
  | cons h p ih =>
    rw [circ_cons]
    push_cast
    rw [ih, hφ _ _ h]
    ring

/-- **Winding obstruction.**  If twice an odd closed walk bounds closed walks of even length
`< 2m`, with `m` odd, then `G` has no `±1`-colouring by `ZMod m`, that is, no map to `C_m`. -/
theorem no_circular_step [Fintype ι] {G : SimpleGraph V} {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {w : V} {W : G.Walk w w} (hW : Odd W.length) {b : ι → V} {F : ∀ i, G.Walk (b i) (b i)}
    (hF : ∀ i, Even (F i).length ∧ (F i).length < 2 * m) (hb : TwiceBounds W b F)
    (c : V → ZMod m) (hc : ∀ u v, G.Adj u v → c v - c u = 1 ∨ c v - c u = -1) : False := by
  classical
  have h2 : (1 : ZMod m) ≠ -1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod m) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  let φ : V → V → ℤ := fun u v => if c v - c u = 1 then 1 else if c v - c u = -1 then -1 else 0
  have key : ∀ u v, G.Adj u v →
      (φ u v = 1 ∧ c v - c u = 1) ∨ (φ u v = -1 ∧ c v - c u = -1) := by
    intro u v h
    rcases hc u v h with h1 | h1
    · left; exact ⟨by simp [φ, h1], h1⟩
    · right; exact ⟨by simp [φ, h1, h2.symm], h1⟩
  have anti : ∀ u v, φ u v = -φ v u := by
    intro u v
    have e : c u - c v = -(c v - c u) := by ring
    simp only [φ]
    rw [e]
    by_cases h1 : c v - c u = 1
    · simp [h1, h2.symm]
    · by_cases h3 : c v - c u = -1
      · simp [h3, h2.symm]
      · have h4 : -(c v - c u) ≠ 1 := fun h => h3 (by rw [← h]; ring)
        have h5 : -(c v - c u) ≠ -1 := fun h => h1 (neg_injective h)
        simp only [h1, h3, h4, h5, ite_false]; rfl
  have hodd : ∀ u v, G.Adj u v → Odd (φ u v) := by
    intro u v h
    rcases key u v h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have habs : ∀ u v, G.Adj u v → |φ u v| ≤ 1 := by
    intro u v h
    rcases key u v h with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hcast : ∀ u v, G.Adj u v → (φ u v : ZMod m) = c v - c u := by
    intro u v h
    rcases key u v h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> simp
  have zero : ∀ i, circ φ (F i) = 0 := by
    intro i
    have h1 : ((circ φ (F i) : ℤ) : ZMod m) = 0 := by rw [circ_cast hcast]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h3 := circ_parity hodd (F i)
    have h4 := circ_abs_le habs (F i)
    obtain ⟨⟨l, hl⟩, hlt⟩ := hF i
    have h5 : (2 : ℤ) ∣ circ φ (F i) := by
      obtain ⟨r, hr⟩ := h3
      exact ⟨r + l, by rw [hl] at hr; push_cast at hr; linarith⟩
    have cop : IsCoprime (2 : ℤ) (m : ℤ) := by
      obtain ⟨r, hr⟩ := hm
      exact ⟨-r, 1, by rw [hr]; push_cast; ring⟩
    have h6 := cop.mul_dvd h5 h1
    apply Int.eq_zero_of_abs_lt_dvd h6
    have : ((F i).length : ℤ) < 2 * m := by exact_mod_cast hlt
    linarith
  have h := hb φ anti
  rw [Finset.sum_eq_zero fun i _ => zero i] at h
  have h7 := circ_parity hodd W
  obtain ⟨r, hr⟩ := h7
  obtain ⟨s, hs⟩ := hW
  rw [hs] at hr
  push_cast at hr
  omega

/-- **Square-free targets.**  If twice an odd closed walk bounds closed 4-walks and `H` has no
4-cycle, then there is no homomorphism `G → H`. -/
theorem no_hom_of_squareFree [Fintype ι] {G : SimpleGraph V} {H : SimpleGraph X}
    (hH : ∀ x y z t, H.Adj x y → H.Adj y z → H.Adj z t → H.Adj t x → x = z ∨ y = t)
    {w : V} {W : G.Walk w w} (hW : Odd W.length) {b : ι → V} {F : ∀ i, G.Walk (b i) (b i)}
    (hF : ∀ i, (F i).length = 4) (hb : TwiceBounds W b F) (f : G →g H) : False := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let ψ : X → X → ℤ := fun x y => if x < y then 1 else if y < x then -1 else 0
  have ψanti : ∀ x y, ψ x y = -ψ y x := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [ψ, h, h.not_gt]
    · simp [ψ, h]
    · simp [ψ, h, h.not_gt]
  let φ : V → V → ℤ := fun u v => ψ (f u) (f v)
  have hodd : ∀ u v, G.Adj u v → Odd (φ u v) := by
    intro u v h
    rcases lt_or_gt_of_ne (f.map_adj h).ne with h | h
    · simp [φ, ψ, h]
    · simp [φ, ψ, h, h.not_gt]
  have four : ∀ (a : V) (p : G.Walk a a), p.length = 4 → circ φ p = 0 := by
    intro a p hp
    match p, hp with
    | .cons (v := x) h1 (.cons (v := y) h2 (.cons (v := z) h3 (.cons h4 .nil))), _ =>
      simp only [circ_cons, circ_nil, φ]
      have e1 := ψanti (f a) (f x)
      have e2 := ψanti (f x) (f y)
      have e3 := ψanti (f y) (f z)
      have e4 := ψanti (f z) (f a)
      rcases hH _ _ _ _ (f.map_adj h1) (f.map_adj h2) (f.map_adj h3) (f.map_adj h4) with e | e
      · rw [← e] at e2 e3 ⊢
        linarith
      · rw [← e] at e3 e4 ⊢
        linarith
  have h := hb φ fun u v => ψanti _ _
  rw [Finset.sum_eq_zero fun i _ => four _ _ (hF i)] at h
  obtain ⟨r, hr⟩ := circ_parity hodd W
  obtain ⟨s, hs⟩ := hW
  rw [hs] at hr
  push_cast at hr
  omega

/-- No homomorphism means at least one deletion. -/
lemma one_le_nhf {G : SimpleGraph V} {H : SimpleGraph X} (h : (G →g H) → False) :
    1 ≤ nhf G H := by
  refine le_sInf ?_
  rintro k ⟨S, ⟨f⟩, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact (h ⟨f, fun {a b} hab => f.map_rel (by simpa using hab)⟩).elim
  · exact_mod_cast hS.card_pos

/-- `|G,H| ≥ 1` for square-free `H` whenever twice an odd closed walk bounds 4-walks. -/
theorem one_le_nhf_of_squareFree [Fintype ι] {G : SimpleGraph V} {H : SimpleGraph X}
    (hH : ∀ x y z t, H.Adj x y → H.Adj y z → H.Adj z t → H.Adj t x → x = z ∨ y = t)
    {w : V} {W : G.Walk w w} (hW : Odd W.length) {b : ι → V} {F : ∀ i, G.Walk (b i) (b i)}
    (hF : ∀ i, (F i).length = 4) (hb : TwiceBounds W b F) : 1 ≤ nhf G H :=
  one_le_nhf (no_hom_of_squareFree hH hW hF hb)

/-- The hypotheses are satisfiable: `K₄` as a quadrangulation of the projective plane, whose three
faces are its Hamilton cycles.  Hence `|K₄,H| ≥ 1` for every square-free `H`. -/
example {H : SimpleGraph X}
    (hH : ∀ x y z t, H.Adj x y → H.Adj y z → H.Adj z t → H.Adj t x → x = z ∨ y = t) :
    1 ≤ nhf (⊤ : SimpleGraph (Fin 4)) H := by
  let G : SimpleGraph (Fin 4) := ⊤
  have a : ∀ {i j : Fin 4}, i ≠ j → G.Adj i j := fun h => h
  let W : G.Walk 0 0 := .cons (a (j := 1) (by decide)) (.cons (a (j := 2) (by decide))
    (.cons (a (by decide)) .nil))
  let A : G.Walk 0 0 := .cons (a (j := 1) (by decide)) (.cons (a (j := 2) (by decide))
    (.cons (a (j := 3) (by decide)) (.cons (a (by decide)) .nil)))
  let B : G.Walk 0 0 := .cons (a (j := 1) (by decide)) (.cons (a (j := 3) (by decide))
    (.cons (a (j := 2) (by decide)) (.cons (a (by decide)) .nil)))
  let C : G.Walk 0 0 := .cons (a (j := 3) (by decide)) (.cons (a (j := 1) (by decide))
    (.cons (a (j := 2) (by decide)) (.cons (a (by decide)) .nil)))
  refine one_le_nhf_of_squareFree hH (W := W) (b := fun _ : Fin 3 => 0) (F := ![A, B, C])
    (by simp [W]; decide) (by intro i; fin_cases i <;> rfl) ?_
  intro φ hφ
  simp only [Fin.sum_univ_three, W]
  change 2 * circ φ _ = circ φ A + circ φ B + circ φ C
  simp only [A, B, C, circ_cons, circ_nil]
  have := hφ 0 3
  have := hφ 1 3
  have := hφ 2 3
  linarith

end NonHom
