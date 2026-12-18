-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import Mathlib.Tactic

/-! # Real dilation of the finite-window pinned Haar factors -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators Pointwise

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem square_preimage_measure (L s : ℝ) (hs : 0 < s) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))
        ((fun y : ℝ × ℝ => s • y) ⁻¹' S) =
      ENNReal.ofReal (s⁻¹ ^ 2) *
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (s * L / 2))) S := by
  rw [Measure.restrict_apply (hS.preimage (measurable_const_smul _)), Measure.restrict_apply hS]
  have hset : (fun y : ℝ × ℝ => s • y) ⁻¹' S ∩ Metric.closedBall 0 (L / 2) =
      s⁻¹ • (S ∩ Metric.closedBall 0 (s * L / 2)) := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs.ne'), inv_inv]
    simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_div_assoc]
    exact and_congr_right fun _ => (mul_le_mul_iff_right₀ hs).symm
  rw [hset, Measure.addHaar_smul]
  congr 2
  simp

/-- Scaling the actual pinned cube multiplies Haar mass by one spatial Jacobian
for each unpinned site. The pinned site remains the Dirac measure at zero. -/
theorem finiteWindow_pinnedHaar_map_smul (L s : ℝ) (hs : 0 < s) {N : ℕ} (a : Fin N) :
    (Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
        else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)))).map
          (MeasurableEquiv.smul₀ s hs.ne') =
      ENNReal.ofReal (s⁻¹ ^ 2) ^ (N - 1) •
        Measure.pi (fun i : Fin N => if i = a then Measure.dirac (0 : ℝ × ℝ)
          else volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (s * L / 2))) := by
  classical
  let ν (R : ℝ) (i : Fin N) :=
    if i = a then Measure.dirac (0 : ℝ × ℝ) else volume.restrict (Metric.closedBall 0 R)
  let e : (Fin N → ℝ × ℝ) ≃ᵐ (Fin N → ℝ × ℝ) := MeasurableEquiv.smul₀ s hs.ne'
  let c := ENNReal.ofReal (s⁻¹ ^ 2)
  have h0 : c ^ (N - 1) ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht : c ^ (N - 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hFinite (R : ℝ) (i : Fin N) : IsFiniteMeasure (ν R i) := by
    unfold ν
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hsite (i : Fin N) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      ν (L / 2) i ((fun y : ℝ × ℝ => s • y) ⁻¹' S) =
        (if i = a then 1 else c) * ν (s * L / 2) i S := by
    by_cases h : i = a
    · have hz : (0 : ℝ × ℝ) ∈ (fun y : ℝ × ℝ => s • y) ⁻¹' S ↔
          (0 : ℝ × ℝ) ∈ S := by
        change s • (0 : ℝ × ℝ) ∈ S ↔ _
        rw [smul_zero]
      simp only [ν, if_pos h, one_mul, Measure.dirac_apply, Set.indicator]
      exact if_congr hz rfl rfl
    · simpa only [ν, ite_eq_right h, c] using square_preimage_measure L s hs S hS
  have hprod : ∏ i : Fin N, (if i = a then 1 else c) = c ^ (N - 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  change (Measure.pi (ν (L / 2))).map e = c ^ (N - 1) • Measure.pi (ν (s * L / 2))
  have hpi : Measure.pi (ν (s * L / 2)) =
      (c ^ (N - 1))⁻¹ • (Measure.pi (ν (L / 2))).map e := by
    refine Measure.pi_eq (fun S hS => ?_)
    rw [Measure.smul_apply, Measure.map_apply e.measurable (MeasurableSet.univ_pi hS)]
    have hpre : e ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun i => (fun y : ℝ × ℝ => s • y) ⁻¹' S i) := by
      ext x
      simp [e]
    rw [hpre, Measure.pi_pi]
    simp only [hsite _ _ (hS _), Finset.prod_mul_distrib, hprod, smul_eq_mul]
    rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
  rw [hpi, smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]

/-- The canonical width-`s` Gaussian recovers the window Gaussian at the scaled
displacement, with the inverse spatial Jacobian. -/
theorem finiteWindow_gaussianPotential_dilate (L s : ℝ) (hL : 0 < L) (hs : 0 < s)
    (x : ℝ × ℝ) :
    TiltedIsing.Impl.Reference.nativeUVTorusPotential (s * L) s (mul_pos hs hL) hs
        (referenceUV_toSquareTorus (s * L) (s • x)) =
      ((s⁻¹ ^ 2 : ℝ) : ℂ) *
        referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L x) := by
  have hp := congrFun (TiltedIsing.Impl.Reference.nativeUVTorusPotential_lift (s * L) s (mul_pos hs hL) hs)
    (s • x)
  simp only [Function.comp_apply] at hp
  rw [hp]
  unfold referencePlanar_widthPeriodicLift
  rw [mul_div_cancel_left₀ L hs.ne', inv_smul_smul₀ hs.ne', inv_pow]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
