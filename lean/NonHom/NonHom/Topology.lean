import NonHom.RatioMetric

/-!
# Topology of the ratio metric: balls are up-cones

`open_problems/metric_topology`, Theorem T1.  If `G ↛ H` then `d(G,H) ≥ 1/|E(G)|`.  Equivalently
the ball of radius `1/|E(G)|` around `G` lies inside the up-set `{H : G → H}`, so up-sets are
open and a graph is approached in `d` only by graphs above it in the homomorphism order.
-/

open SimpleGraph Finset

namespace NonHom

open Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G ↛ H`, the kept fraction satisfies `s(G,H)·|E(G)| + 1 ≤ |E(G)|`. -/
theorem sep_mul_card_add_one_le [Nonempty W] (h : ¬ Nonempty (G →g H)) :
    sep G H * G.edgeFinset.card + 1 ≤ G.edgeFinset.card := by
  obtain ⟨n, hn, hle⟩ := sep_mul_card_add_nhf_le (G := G) (H := H)
  have hne : nhf G H ≠ 0 := fun h0 => h (nhf_eq_zero_iff.mp h0)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd (nonpos_iff_eq_zero.mp (by exact_mod_cast hn)) hne
    · exact h0
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  linarith

/-- **T1.**  If `G ↛ H` then `d(G,H)·|E(G)| ≥ 1`, i.e. `d(G,H) ≥ 1/|E(G)|`. -/
theorem one_le_rdist_mul_card [Nonempty V] [Nonempty W] (h : ¬ Nonempty (G →g H)) :
    1 ≤ rdist G H * G.edgeFinset.card := by
  have h1 := sep_mul_card_add_one_le h
  have a0 := sep_nonneg (G := G) (H := H)
  have b0 := sep_nonneg (G := H) (H := G)
  have b1 := sep_le_one (G := H) (H := G)
  have hc : (0 : ℝ) ≤ G.edgeFinset.card := by positivity
  unfold rdist
  -- 1 - s s' ≥ 1 - s because s' ≤ 1 and s ≥ 0
  have : sep G H * sep H G * G.edgeFinset.card ≤ sep G H * G.edgeFinset.card :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a0 b1) hc
  nlinarith

/-- **T1, ball form.**  Every graph within distance `< 1/|E(G)|` of `G` receives a homomorphism
from `G`. -/
theorem hom_of_rdist_mul_card_lt_one [Nonempty V] [Nonempty W]
    (hd : rdist G H * G.edgeFinset.card < 1) : Nonempty (G →g H) := by
  by_contra h
  exact absurd (one_le_rdist_mul_card h) (not_le.mpr hd)

section further

variable {X : Type*} [Fintype X] {K : SimpleGraph X}

/-- **Up-sets are closed.**  If `G → K` but `G ↛ H` then `d(K,H) ≥ 1/|E(G)|`.  Together with T1
(up-sets are open) this makes every up-set `{K : G → K}` clopen, so the space of cores is
totally disconnected. -/
theorem one_le_rdist_mul_card_of_hom [Nonempty V] [Nonempty W] [Nonempty X]
    (hGK : Nonempty (G →g K)) (h : ¬ Nonempty (G →g H)) :
    1 ≤ rdist K H * G.edgeFinset.card := by
  have h1 := sep_mul_card_add_one_le h
  have hGK1 : sep G K = 1 := sep_eq_one_iff.mpr hGK
  have hcomp : sep G K * sep K H ≤ sep G H := sep_mul_le
  rw [hGK1, one_mul] at hcomp
  have a0 := sep_nonneg (G := K) (H := H)
  have b1 := sep_le_one (G := H) (H := K)
  have hc : (0 : ℝ) ≤ G.edgeFinset.card := by positivity
  have : sep K H * sep H K * G.edgeFinset.card ≤ sep K H * G.edgeFinset.card :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a0 b1) hc
  have : sep K H * G.edgeFinset.card ≤ sep G H * G.edgeFinset.card :=
    mul_le_mul_of_nonneg_right hcomp hc
  unfold rdist
  nlinarith

/-- **No midpoints across a gap.**  Let `G → H`, and suppose `G` is a best non-host for `H`
against `K`: if `H ↛ K` then `s(H,K) ≤ s(H,G)`.  Then `K` is not closer than `d(G,H)` to both
`G` and `H`. -/
theorem rdist_le_max_of_gap [Nonempty V] [Nonempty W] [Nonempty X]
    (hGH : Nonempty (G →g H)) (hmin : ¬ Nonempty (H →g K) → sep H K ≤ sep H G) :
    rdist G H ≤ max (rdist G K) (rdist K H) := by
  have hGH1 : sep G H = 1 := sep_eq_one_iff.mpr hGH
  have e1 : rdist G H = 1 - sep H G := by unfold rdist; rw [hGH1, one_mul]
  rw [e1]
  by_cases hHK : Nonempty (H →g K)
  · -- `H → K`: then `s(K,G) ≤ s(H,G)`, so `d(G,K) ≥ 1 - s(H,G)`
    have hHK1 : sep H K = 1 := sep_eq_one_iff.mpr hHK
    have hc : sep H K * sep K G ≤ sep H G := sep_mul_le
    rw [hHK1, one_mul] at hc
    have a0 := sep_nonneg (G := K) (H := G)
    have b1 := sep_le_one (G := G) (H := K)
    have : rdist G K ≥ 1 - sep H G := by
      unfold rdist
      have : sep G K * sep K G ≤ sep K G := mul_le_of_le_one_left a0 b1
      linarith
    exact le_max_of_le_left this
  · have hc := hmin hHK
    have a0 := sep_nonneg (G := H) (H := K)
    have b1 := sep_le_one (G := K) (H := H)
    have : rdist K H ≥ 1 - sep H G := by
      unfold rdist
      have : sep K H * sep H K ≤ sep H K := mul_le_of_le_one_left a0 b1
      linarith
    exact le_max_of_le_right this

end further

end NonHom
