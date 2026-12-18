-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNearestModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Uniform packing estimate on shifted reciprocal grids -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Metric Set
open scoped Classical

private theorem rgFourierClosedBall_realVolume (p : FourierTorus) (r : ℝ) (hr : 0 ≤ r) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    (volume : Measure FourierTorus).real (closedBall p r) = (min (2 * Real.pi) (2*r)) ^ 2 := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← closedBall_prod_same, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    AddCircle.volume_closedBall, AddCircle.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), ← pow_two]

/-- The number of centers within radius `R/N` of a point of the Fourier torus
is bounded uniformly in the twist and scale. This is the near-cell count
in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The same bound, quadratic in `R`, is available for
dyadic annular summation. -/
theorem rgMomentumGrid_card_near_le (T : RGTorusShape) {H R : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H) (hR : 0 ≤ R)
    (θ : ℝ × ℝ) (p : FourierTorus) :
    let d := min (Real.pi / (3*H)) Real.pi
    ((Finset.filter (fun k => dist k p ≤ R / (T.scale : ℝ))
      (rgMomentumGrid T.basis θ)).card : ℝ) ≤ ((R+d)/d)^2 := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  dsimp only
  let N : ℝ := T.scale
  let d := min (Real.pi / (3*H)) Real.pi
  let S := (rgMomentumGrid T.basis θ).filter (fun k => dist k p ≤ R / N)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hdπ : d ≤ Real.pi := min_le_right _ _
  have hrad : d/N ≤ Real.pi := (div_le_self hd.le hN₁).trans hdπ
  have hsep : 2*(d/N) < Real.pi/(H*N) := by
    have h := min_le_left (Real.pi / (3*H)) Real.pi
    change d ≤ Real.pi / (3*H) at h
    have h1 := (le_div_iff₀ (by positivity : 0 < 3*H)).mp h
    apply (lt_div_iff₀ (mul_pos hH hN)).2
    rw [show 2*(d/N)*(H*N) = 2*d*H by field_simp]
    nlinarith [mul_pos hd hH]
  have hdisj : Set.PairwiseDisjoint (↑S : Set FourierTorus) (fun k => closedBall k (d/N)) := by
    intro k hk l hl hne
    have hkg := (Finset.mem_filter.mp hk).1
    have hlg := (Finset.mem_filter.mp hl).1
    apply closedBall_disjoint_closedBall
    rw [← two_mul]
    exact hsep.trans_le (rgMomentumGrid_dist_ge_of_ne T hH hshape θ hkg hlg hne)
  have hcontain : (⋃ k ∈ S, closedBall k (d/N)) ⊆ closedBall p ((R+d)/N) := by
    intro x hx
    obtain ⟨k, hk, hdist⟩ := mem_iUnion₂.mp hx
    exact mem_closedBall.mpr ((dist_triangle x k p).trans (by
      rw [add_div]
      linarith [mem_closedBall.mp hdist, (Finset.mem_filter.mp hk).2]))
  have hv : (volume : Measure FourierTorus).real (⋃ k ∈ S, closedBall k (d/N)) =
      (S.card : ℝ) * (2*(d/N))^2 := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)]
    simp_rw [rgFourierClosedBall_realVolume _ _ (by positivity : 0 ≤ d/N),
      min_eq_right (by linarith : 2*(d/N) ≤ 2*Real.pi)]
    simp
  have hout : (volume : Measure FourierTorus).real (closedBall p ((R+d)/N)) ≤
      (2*((R+d)/N))^2 := by
    rw [rgFourierClosedBall_realVolume _ _ (by positivity)]
    exact pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) _
  have ht := (measureReal_mono (μ := (volume : Measure FourierTorus)) hcontain
    (measure_ne_top _ _)).trans hout
  rw [hv] at ht
  change (S.card : ℝ) ≤ ((R+d)/d)^2
  rw [show ((R+d)/d)^2 = (2*((R+d)/N))^2 / (2*(d/N))^2 by
    field_simp]
  exact (le_div_iff₀ (by positivity)).2 ht

/-- The near-cell set at the two zeros has a bound independent of scale
and twist, as used in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem rgMomentumGrid_card_near_two_le (T : RGTorusShape) {H R : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H) (hR : 0 ≤ R)
    (θ : ℝ × ℝ) (p₁ p₂ : FourierTorus) :
    let d := min (Real.pi / (3*H)) Real.pi
    ((Finset.filter
      (fun k => dist k p₁ ≤ R / (T.scale : ℝ) ∨ dist k p₂ ≤ R / (T.scale : ℝ))
      (rgMomentumGrid T.basis θ)).card : ℝ) ≤ 2 * ((R+d)/d)^2 := by
  dsimp only
  rw [Finset.filter_or]
  have h₁ := rgMomentumGrid_card_near_le T hH hshape hR θ p₁
  have h₂ := rgMomentumGrid_card_near_le T hH hshape hR θ p₂
  dsimp only at h₁ h₂
  have h := Finset.card_union_le
    ((rgMomentumGrid T.basis θ).filter (fun k => dist k p₁ ≤ R / (T.scale : ℝ)))
    ((rgMomentumGrid T.basis θ).filter (fun k => dist k p₂ ≤ R / (T.scale : ℝ)))
  have h' := Nat.cast_le (α := ℝ).mpr h
  push_cast at h'
  linarith

end TiltedIsing.Impl.Transfer
