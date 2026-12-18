-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Dressed one-plaquette kinetic mass at the first inner shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell MeasureTheory

/-- The normalized mass of the first inner, central-lift band of
(C.3), p. 86. -/
noncomputable def secondShellMass : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, shellLift 1 p

private theorem secondShellLift_nonneg (p : ℝ × ℝ) : 0 ≤ shellLift 1 p := by
  change 0 ≤ GMT17NativeShell.cutoff 1 p - GMT17NativeShell.cutoff 2 p
  by_cases h : GMT17NativeShell.cutoff 2 p = 0
  · rw [h, sub_zero]
    exact (cutoff_range 1 p).1
  · have hχ : GMT17NativeShell.cutoff 1 p = 1 := by
      have he := cutoff_mul_next 1 p
      exact (mul_left_inj' h).mp (he.trans (one_mul _).symm)
    rw [hχ]
    exact sub_nonneg.mpr (cutoff_range 2 p).2

private theorem secondShellLift_hasCompactSupport : HasCompactSupport (shellLift 1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (2 * Real.pi / 3))
  intro p hp
  by_contra h
  have hn : 2 * Real.pi / 3 < ‖p‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hn
  have ho : 2 * Real.pi / 3 ≤ |p.1| ∨ 2 * Real.pi / 3 ≤ |p.2| :=
    hn.imp le_of_lt le_of_lt
  apply hp
  rw [shellLift, cutoffLift_zero_of_axis _ ho, cutoffLift_zero_of_axis _ ho, sub_self]

private theorem secondShellLift_continuous : Continuous (shellLift 1) :=
  ((cutoffLift_gevrey 1).1.sub (cutoffLift_gevrey 2).1).continuous

/-- The normalized mass is strictly positive. At the center of the
transition the upper cutoff is one half and the lower cutoff is zero. -/
theorem secondShellMass_pos : 0 < secondShellMass := by
  unfold secondShellMass
  refine mul_pos (by positivity) (secondShellLift_continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    secondShellLift_hasCompactSupport secondShellLift_nonneg (x := middleMomentum 1) ?_)
  change GMT17NativeShell.shell 1 (middleMomentum 1) ≠ 0
  rw [GMT17NativeShell.shell, (middleMomentum_cutoffs 1).1, (middleMomentum_cutoffs 1).2]
  norm_num

private theorem secondDressedProfile_zero (p : ℝ × ℝ) :
    secondDressedProfile 0 p = (shellLift 1 p : ℂ) := by
  simp [secondDressedProfile]

private theorem secondDressing_norm_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {χ : ℝ}
    (hχ : 0 ≤ χ ∧ χ ≤ 1) : 1 / 2 ≤ ‖1 + z * (χ : ℂ)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-(z * (χ : ℂ)))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hχ.1] at h
  have hm := mul_le_of_le_one_right (norm_nonneg z) hχ.2
  linarith

private theorem secondDressedProfile_integrable {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Integrable (secondDressedProfile z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hc (j : ℕ) : Continuous (fun p => (cutoffLift j p : ℂ)) :=
      Complex.continuous_ofReal.comp (cutoffLift_gevrey j).1.continuous
    refine ((Complex.continuous_ofReal.comp secondShellLift_continuous).mul continuous_const).div
      (continuous_const.add (continuous_const.mul (hc 1))) (fun p => ?_)
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (secondDressing_norm_lower hz (cutoffLift_range 1 p)))
  · refine secondShellLift_hasCompactSupport.mono fun p hp => ?_
    by_contra h
    have he : shellLift 1 p = 0 := by
      simpa only [Function.mem_support, not_not] using h
    exact hp (by simp [secondDressedProfile, he])

private theorem secondDressedProfile_sub_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (p : ℝ × ℝ) :
    ‖secondDressedProfile z p - secondDressedProfile 0 p‖ ≤
      (2 * ‖z‖) * shellLift 1 p := by
  let χ := cutoffLift 1 p
  let f := shellLift 1 p
  have hf : 0 ≤ f := secondShellLift_nonneg p
  have hχ : 0 ≤ χ ∧ χ ≤ 1 := cutoffLift_range 1 p
  have hD := secondDressing_norm_lower hz hχ
  have hn : (1 + z * (χ : ℂ)) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hD)
  rw [secondDressedProfile, secondDressedProfile_zero]
  change ‖(f : ℂ) * (1 + z) / (1 + z * (χ : ℂ)) - (f : ℂ)‖ ≤ (2 * ‖z‖) * f
  rw [div_sub' hn]
  have he : (f : ℂ) * (1 + z) - (1 + z * (χ : ℂ)) * (f : ℂ) =
      (f : ℂ) * z * ((1 - χ : ℝ) : ℂ) := by push_cast; ring
  rw [he, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (secondShellLift_nonneg p),
    abs_of_nonneg (sub_nonneg.mpr hχ.2)]
  calc
    _ ≤ (f * ‖z‖ * (1 - χ)) / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hf (norm_nonneg z)) (sub_nonneg.mpr hχ.2))
        (by norm_num : (0 : ℝ) < 1 / 2) hD
    _ ≤ (f * ‖z‖ * 1) / (1 / 2) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ hχ.1) (mul_nonneg
          (secondShellLift_nonneg p) (norm_nonneg _))) (by norm_num)
    _ = _ := by ring

/-- At zero relative ratio the horizontal line of the first inner
shell is the strictly positive normalized mass. -/
theorem planeSecondPhysicalLine_e₁_zero :
    planeSecondPhysicalLine 0 e₁ = (secondShellMass : ℂ) := by
  rw [planeSecondPhysicalLine_e₁ (by simp), secondShellMass]
  simp_rw [secondDressedProfile_zero]
  rw [integral_complex_ofReal]
  push_cast
  rfl

/-- With its actual incoming ratio, the change of the horizontal line
is at most twice the undressed mass times the size of that ratio. -/
theorem planeSecondPhysicalLine_e₁_sub_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖planeSecondPhysicalLine z e₁ - (secondShellMass : ℂ)‖ ≤
      (2 * secondShellMass) * ‖z‖ := by
  rw [← planeSecondPhysicalLine_e₁_zero,
    planeSecondPhysicalLine_e₁ (hz.trans_lt (by norm_num)),
    planeSecondPhysicalLine_e₁ (by simp), ← mul_sub,
    ← integral_sub (secondDressedProfile_integrable hz) (secondDressedProfile_integrable (by simp))]
  let n := ((2 * Real.pi) ^ 2)⁻¹
  have hn : 0 ≤ n := by positivity
  have he : ‖((2 * (Real.pi : ℂ)) ^ 2)⁻¹‖ = n := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hI : Integrable (shellLift 1) :=
    secondShellLift_continuous.integrable_of_hasCompactSupport secondShellLift_hasCompactSupport
  have h := norm_integral_le_of_norm_le (hI.const_mul (2 * ‖z‖))
    (Filter.Eventually.of_forall (secondDressedProfile_sub_norm_le hz))
  rw [norm_mul, he]
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by unfold secondShellMass; ring)

/-- The first inner one-plaquette table with the incoming square
rescaling of (6.46), p. 53. This is a coefficient in the bare quartic
coordinate of GMT17. -/
noncomputable def secondPreparedKineticTable (z : ℂ) : ℂ :=
  (-1 / 8 : ℂ) * (planeSecondPhysicalLine z e₁ / (1 + z)^2)

/-- The undressed table is negative and its exact value in the
native quartic coordinate is minus one eighth of the shell mass. -/
theorem secondPreparedKineticTable_zero :
    secondPreparedKineticTable 0 = (-1 / 8 : ℂ) * (secondShellMass : ℂ) := by
  simp [secondPreparedKineticTable, planeSecondPhysicalLine_e₁_zero]

/-- The incoming dressing and rescaling of the one-plaquette term
change its table coefficient by at most three times the shell mass
times the incoming ratio. Multiplication by the bare activity
therefore makes this error quadratic on a linear incoming prefix. -/
theorem secondPreparedKineticTable_sub_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖secondPreparedKineticTable z - secondPreparedKineticTable 0‖ ≤
      3 * secondShellMass * ‖z‖ := by
  have h := chartQuarticIncrement_sub_le_of_outgoingRatios
    (planeSecondPhysicalLine z e₁) (secondShellMass : ℂ) z 0 0 hz (by simp)
  change ‖(planeSecondPhysicalLine z e₁ / (1 + z)^2 - 0) -
    ((secondShellMass : ℂ) / (1 + 0)^2 - 0)‖ ≤ _ at h
  simp only [sub_zero, add_zero, one_pow, div_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos secondShellMass_pos] at h
  have hb : ‖planeSecondPhysicalLine z e₁ / (1 + z)^2 - (secondShellMass : ℂ)‖ ≤
      24 * secondShellMass * ‖z‖ := by
    calc
      _ ≤ 4 * ((2 * secondShellMass) * ‖z‖) + 16 * secondShellMass * ‖z‖ :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_left
          (planeSecondPhysicalLine_e₁_sub_norm_le hz) (by norm_num : (0 : ℝ) ≤ 4))
            le_rfl)
      _ = _ := by ring
  rw [secondPreparedKineticTable_zero, secondPreparedKineticTable, ← mul_sub, norm_mul]
  have hc : ‖(-1 / 8 : ℂ)‖ = (1 / 8 : ℝ) := by norm_num [norm_div]
  rw [hc]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Native
