-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceComposition
public import TiltedIsing.Impl.RG.InfraredShellInstanceTransition
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets
import Mathlib.Tactic

/-! # A concrete even real external cutoff

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Proposition 5.16 [`prop:infrared-input`]. The radial profile is one on the
product-norm unit ball and vanishes outside the radius-two ball.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Smooth radial profile, with inner Euclidean radius √2 and outer radius 2. -/
noncomputable def infraredExternalCutoffProfile (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((4-(q.1^2+q.2^2))/2)

theorem infraredExternalCutoffProfile_contDiff :
    ContDiff ℝ ∞ infraredExternalCutoffProfile := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem infraredExternalCutoffProfile_even (q : ℝ × ℝ) :
    infraredExternalCutoffProfile (-q) = infraredExternalCutoffProfile q := by
  simp [infraredExternalCutoffProfile]

theorem infraredExternalCutoffProfile_zero (q : ℝ × ℝ) (hq : 2 ≤ momentumNorm q) :
    infraredExternalCutoffProfile q = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hs : momentumNorm q ^ 2 = q.1^2+q.2^2 := Real.sq_sqrt (by positivity)
  nlinarith [momentumNorm_nonneg q]

theorem infraredExternalCutoffProfile_one (q : ℝ × ℝ) (hq : ‖q‖ ≤ 1) :
    infraredExternalCutoffProfile q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hx : |q.1| ≤ 1 := (norm_fst_le q).trans hq
  have hy : |q.2| ≤ 1 := (norm_snd_le q).trans hq
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  nlinarith [sq_nonneg (q.1-1),sq_nonneg (q.1+1),
    mul_nonneg (by linarith : 0 ≤ 1-q.1) (by linarith : 0 ≤ 1+q.1),
    mul_nonneg (by linarith : 0 ≤ 1-q.2) (by linarith : 0 ≤ 1+q.2)]

/-- Linear Hessian of the squared-radius transition coordinate. -/
noncomputable def infraredExternalCutoffHessian :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (-1 : ℝ) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The transition coordinate has its actual quadratic differential. -/
theorem infraredExternalCutoffCoordinate_fderiv (q : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => (4-(y.1^2+y.2^2))/2) q = infraredExternalCutoffHessian q := by
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)).const_sub (4 : ℝ)
  have he := hd.mul_const ((2 : ℝ)⁻¹)
  simp only [Pi.add_apply] at he
  simp only [div_eq_mul_inv]
  rw [he.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [infraredExternalCutoffHessian]
  ring

/-- Product norm is no larger than Euclidean momentum radius. -/
theorem infraredExternal_productNorm_le_momentumNorm (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs q.1])
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs q.2])

/-- Global Gevrey-2 bounds for the concrete radial cutoff. -/
theorem infraredExternalCutoffProfile_gevreyTwo : IsGevreyTwo infraredExternalCutoffProfile := by
  obtain ⟨A,B,hA,hB,hjet⟩ := shellTransition_iteratedDeriv_gevrey_bound
  let R : ℝ := B*(3*‖infraredExternalCutoffHessian‖+1)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨infraredExternalCutoffProfile_contDiff,A,R,hA,hR,?_⟩
  intro n q
  by_cases hq : ‖q‖ ≤ 2
  · have h := shellScalar_quadratic_iteratedFDeriv_bound Real.smoothTransition
      Real.smoothTransition.contDiff A B hA hB hjet
      (fun y : ℝ × ℝ => (4-(y.1^2+y.2^2))/2) (by fun_prop)
      infraredExternalCutoffHessian infraredExternalCutoffCoordinate_fderiv q hq n 0
    change ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ =>
      Real.smoothTransition ((4-(y.1^2+y.2^2))/2)) q‖ ≤ _
    simpa only [R, iteratedDeriv_zero, pow_zero, mul_one, Nat.add_zero] using h
  · have hnear : infraredExternalCutoffProfile =ᶠ[nhds q] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
      have ho : ∀ᶠ y in nhds q, 2 < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hq)
      filter_upwards [ho] with y hy
      exact infraredExternalCutoffProfile_zero y (hy.le.trans (infraredExternal_productNorm_le_momentumNorm y))
    rw [(hnear.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    cases n <;> simp only [norm_iteratedFDeriv_zero, norm_zero, iteratedFDeriv_succ_const, Pi.zero_apply] <;> positivity

/-- The profile has the support required by `firstExternalNode`. -/
theorem infraredExternalCutoffProfile_support :
    Function.support (fun q => (infraredExternalCutoffProfile q : ℂ)) ⊆
      Metric.closedBall (0 : ℝ × ℝ) 2 := by
  intro q hq
  by_contra hn
  have hh : 2 < ‖q‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hn
  exact hq (by simp [infraredExternalCutoffProfile_zero q
    (hh.le.trans (infraredExternal_productNorm_le_momentumNorm q))])

end TiltedIsing.Impl.RG
