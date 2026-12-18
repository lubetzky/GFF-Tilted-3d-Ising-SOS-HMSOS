-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightLatticeTestedExpansion
import Mathlib.Tactic

/-!
# Regularity of lattice multipliers

For an absolutely summable lattice kernel `a`, the multiplier `p ↦ ∑_x e^{-ip·x} a(x)` is
continuous (`continuous_latticeMultiplier`); if moreover `∑_x |x| |a(x)| < ∞`, its variation from
zero is at most `|p| ∑_x |x| |a(x)|` (`norm_sub_latticeMultiplier_le`), the lattice first moment of
the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`].
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The multiplier of an `ℓ¹` lattice kernel is continuous. -/
theorem continuous_latticeMultiplier {a : ℤ × ℤ → ℂ} (ha : Summable fun x => ‖a x‖) :
    Continuous (latticeMultiplier a) := by
  unfold latticeMultiplier
  refine continuous_tsum (u := fun x => ‖a x‖) (fun x => ?_) ha (fun x p => ?_)
  · have := continuous_heightTestPhase' (-x)
    fun_prop
  · rw [norm_mul, norm_heightTestPhase, one_mul]

/-- The lattice phase is within `|p| |x|` of `1`. -/
theorem norm_heightTestPhase_sub_one_le (p : Plane) (x : ℤ × ℤ) :
    ‖heightTestPhase p x - 1‖ ≤ ‖p‖ * Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) := by
  unfold heightTestPhase
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := heightTestAngle p x)).trans ?_
  rw [Real.norm_eq_abs, heightTestAngle]
  have hp : ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq_abs]
  rw [hp, ← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (p 0 * (x.2 : ℝ) - p 1 * (x.1 : ℝ))]

/-- The variation from zero of the multiplier of a kernel with a finite first moment. -/
theorem norm_sub_latticeMultiplier_le {a : ℤ × ℤ → ℂ} (ha : Summable fun x => ‖a x‖)
    (ha1 : Summable fun x : ℤ × ℤ => Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) * ‖a x‖)
    (p : Plane) :
    ‖latticeMultiplier a p - latticeMultiplier a 0‖ ≤
      ‖p‖ * ∑' x : ℤ × ℤ, Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) * ‖a x‖ := by
  have hs : ∀ q : Plane, Summable fun x : ℤ × ℤ => heightTestPhase q (-x) * a x := fun q =>
    ha.of_norm_bounded_eventually (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, norm_heightTestPhase, one_mul])
  have h0 : ∀ x : ℤ × ℤ, heightTestPhase 0 (-x) = 1 := fun x => by
    simp [heightTestPhase, heightTestAngle]
  have hd : latticeMultiplier a p - latticeMultiplier a 0 =
      ∑' x : ℤ × ℤ, (heightTestPhase p (-x) - 1) * a x := by
    unfold latticeMultiplier
    rw [← (hs p).tsum_sub (hs 0)]
    refine tsum_congr fun x => ?_
    rw [h0, sub_mul, one_mul]
  rw [hd, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) (ha1.mul_left ‖p‖)
    rw [norm_mul]
    have := norm_heightTestPhase_sub_one_le p (-x)
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq] at this
    calc _ ≤ ‖p‖ * Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) * ‖a x‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  · refine Summable.tsum_le_tsum (fun x => ?_) ?_ (ha1.mul_left ‖p‖)
    · rw [norm_mul]
      have := norm_heightTestPhase_sub_one_le p (-x)
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq] at this
      calc _ ≤ ‖p‖ * Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) * ‖a x‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := by ring
    · refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) (ha1.mul_left ‖p‖)
      rw [norm_mul]
      have := norm_heightTestPhase_sub_one_le p (-x)
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq] at this
      calc _ ≤ ‖p‖ * Real.sqrt (((x.1 : ℝ)) ^ 2 + ((x.2 : ℝ)) ^ 2) * ‖a x‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := by ring

end

end TiltedIsing.Impl.Height

