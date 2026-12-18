-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceCutoff
public import TiltedIsing.Impl.RG.InfraredShellInstanceComposition
public import TiltedIsing.Impl.RG.InfraredShellInstanceTransition
import Mathlib.Tactic

/-! # Nonvacuity of the full infrared shell carrier

The actual honeycomb symbol and the explicit radial Gevrey cutoff realize
the shell assumptions at §5.4.1 [`sec:infrared-scales`].
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Linear Hessian of the squared-radius transition coordinate. -/
noncomputable def honeycombCutoffHessian :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (-2/3 : ℝ) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The transition coordinate has its actual quadratic differential. -/
theorem honeycombCutoffCoordinate_fderiv (q : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => (4-(y.1^2+y.2^2))/3) q = honeycombCutoffHessian q := by
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)).const_sub (4 : ℝ)
  have he := hd.mul_const ((3 : ℝ)⁻¹)
  simp only [Pi.add_apply] at he
  simp only [div_eq_mul_inv]
  rw [he.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [honeycombCutoffHessian]
  ring

/-- Product norm is no larger than Euclidean momentum radius. -/
theorem honeycomb_productNorm_le_momentumNorm (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs q.1])
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by nlinarith [sq_abs q.2])

/-- Global Gevrey-2 bounds for the concrete radial cutoff. -/
theorem honeycombShellCutoff_gevreyTwo : IsGevreyTwo honeycombShellCutoff := by
  obtain ⟨A,B,hA,hB,hjet⟩ := shellTransition_iteratedDeriv_gevrey_bound
  let R : ℝ := B*(3*‖honeycombCutoffHessian‖+1)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨honeycombShellCutoff_contDiff,A,R,hA,hR,?_⟩
  intro n q
  by_cases hq : ‖q‖ ≤ 2
  · have h := shellScalar_quadratic_iteratedFDeriv_bound Real.smoothTransition
      Real.smoothTransition.contDiff A B hA hB hjet
      (fun y : ℝ × ℝ => (4-(y.1^2+y.2^2))/3) (by fun_prop)
      honeycombCutoffHessian honeycombCutoffCoordinate_fderiv q hq n 0
    change ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ =>
      Real.smoothTransition ((4-(y.1^2+y.2^2))/3)) q‖ ≤ _
    simpa only [R, iteratedDeriv_zero, pow_zero, mul_one, Nat.add_zero] using h
  · have hnear : honeycombShellCutoff =ᶠ[nhds q] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
      have ho : ∀ᶠ y in nhds q, 2 < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hq)
      filter_upwards [ho] with y hy
      exact honeycombShellCutoff_zero y (hy.le.trans (honeycomb_productNorm_le_momentumNorm y))
    rw [(hnear.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    cases n <;> simp only [norm_iteratedFDeriv_zero, norm_zero, iteratedFDeriv_succ_const, Pi.zero_apply] <;> positivity

/-- An actual inhabitant of the full shell carrier with the honeycomb symbol,
its prescribed simple zeros, and the explicit decreasing radial cutoff. -/
noncomputable def honeycombInfraredShellData : InfraredShellData :=
  honeycombInfraredShellData_of_gevreyTwo honeycombShellCutoff_gevreyTwo

/-- The instance has precisely the source's equal-weight dispersion. -/
theorem honeycombInfraredShellData_symbol (q : ℝ × ℝ) :
    honeycombInfraredShellData.D q =
      1 + Complex.exp (Complex.I*(q.1 : ℂ)) + Complex.exp (Complex.I*(q.2 : ℂ)) := rfl

end TiltedIsing.Impl.RG
