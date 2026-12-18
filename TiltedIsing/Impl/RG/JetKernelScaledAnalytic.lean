-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNonlinearAnalytic
import Mathlib.Tactic

/-! # Analytic multilinear series with the trimming constant

Trimming multiplies every homogeneous coefficient by
one constant cR; it does not change the convergence radius.
-/

public section
open Classical
open scoped NNReal ENNReal
namespace TiltedIsing.Impl.RG

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The uniform trimming factor leaves the radius unchanged. -/
theorem jetKernelNonlinear_radius_ge_of_scaled_operatorBounds
    (P : FormalMultilinearSeries ℂ E F) (lam cR : ℝ) (hlam : 0 < lam) (hcR : 0 ≤ cR)
    (hzero : P 0 = 0) (hone : P 1 = 0)
    (hP : ∀ k, ‖P (k + 2)‖ ≤ cR * jetKernelOneStepMajorant k lam 1) :
    ENNReal.ofReal lam⁻¹ ≤ P.radius := by
  let r : ℝ≥0 := ⟨lam⁻¹, (inv_pos.mpr hlam).le⟩
  have hr : lam * (r : ℝ) = 1 := mul_inv_cancel₀ hlam.ne'
  have hb : (r : ENNReal) ≤ P.radius := by
    apply P.le_radius_of_bound (cR * lam * (r : ℝ) ^ 2)
    intro n
    rcases n with _ | _ | k
    · simp only [hzero, norm_zero, zero_mul]; positivity
    · simp only [hone, norm_zero, zero_mul]; positivity
    · calc
        ‖P (k + 2)‖ * (r : ℝ) ^ (k + 2) ≤
            (cR * jetKernelOneStepMajorant k lam 1) * (r : ℝ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg r.property _)
        _ = cR * jetKernelOneStepMajorant k lam (r : ℝ) := by
          simp only [jetKernelOneStepMajorant, one_pow, mul_one, mul_pow, pow_add]
          ring
        _ ≤ cR * (lam * (r : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (jetKernelOneStepMajorant_le k lam r hlam.le r.property hr.le).2 hcR
        _ ≤ cR * lam * (r : ℝ) ^ 2 := by
          have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hp
            (by positivity : 0 ≤ cR * lam * (r : ℝ) ^ 2)]
  rw [ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hlam).le]
  exact hb

/-- The series has its actual power-series expansion on the full small-activity ball. -/
theorem jetKernelNonlinear_hasFPowerSeriesOnBall_of_scaled_operatorBounds [CompleteSpace F]
    (P : FormalMultilinearSeries ℂ E F) (lam cR : ℝ) (hlam : 0 < lam) (hcR : 0 ≤ cR)
    (hzero : P 0 = 0) (hone : P 1 = 0)
    (hP : ∀ k, ‖P (k + 2)‖ ≤ cR * jetKernelOneStepMajorant k lam 1) :
    HasFPowerSeriesOnBall P.sum P 0 (ENNReal.ofReal lam⁻¹) := by
  have hb := jetKernelNonlinear_radius_ge_of_scaled_operatorBounds P lam cR hlam hcR hzero hone hP
  have hr : 0 < ENNReal.ofReal lam⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hlam)
  exact (P.hasFPowerSeriesOnBall (hr.trans_le hb)).mono hr hb

/-- The marked branching series has the actual Fréchet derivative with
the differential bound multiplied once by the trimming constant. -/
theorem jetKernelBranching_hasFDerivAt_of_scaled_operatorBounds [CompleteSpace F]
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (lam cR : ℝ) (hlam : 0 < lam) (hcR : 0 < cR)
    (hB : ∀ k, ‖B k‖ ≤ cR * jetKernelOneStepMajorant k lam 1)
    (V : E) (hsmall : lam * ‖V‖ ≤ 1) :
    ∃ L : E →L[ℂ] F, HasFDerivAt (fun x => ∑' k, B k (fun _ => x)) L V ∧
      ‖L‖ ≤ cR * (4 * lam * ‖V‖) := by
  let B₀ := fun k => ((cR⁻¹ : ℝ) : ℂ) • B k
  have hB₀ (k : ℕ) : ‖B₀ k‖ ≤ jetKernelOneStepMajorant k lam 1 := by
    change ‖((cR⁻¹ : ℝ) : ℂ) • B k‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcR)]
    calc
      cR⁻¹ * ‖B k‖ ≤ cR⁻¹ * (cR * jetKernelOneStepMajorant k lam 1) :=
        mul_le_mul_of_nonneg_left (hB k) (inv_pos.mpr hcR).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcR.ne', one_mul]
  have he (x : E) : (∑' k, B k (fun _ => x)) =
      (cR : ℂ) • ∑' k, B₀ k (fun _ => x) := by
    rw [← tsum_const_smul'' (cR : ℂ)]
    apply tsum_congr
    intro k
    simp only [B₀, ContinuousMultilinearMap.smul_apply, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcR.ne', Complex.ofReal_one, one_smul]
  obtain ⟨hd, hb⟩ := jetKernelOneStep_hasFDerivAt_series_of_operatorBounds B₀ lam hlam hB₀ V hsmall
  refine ⟨(cR : ℂ) • (∑' k, jetKernelOneStepDiagonalDerivative (B₀ k) V), ?_, ?_⟩
  · have he' : (fun x => ∑' k, B k (fun _ => x)) =
        fun x => (cR : ℂ) • ∑' k, B₀ k (fun _ => x) := funext he
    rw [he']
    exact hd.const_smul (cR : ℂ)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR]
    exact mul_le_mul_of_nonneg_left hb hcR.le

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelNonlinear_radius_ge_of_scaled_operatorBounds`

```lean
theorem jetKernelNonlinear_radius_ge_of_scaled_operatorBounds
 (P: FormalMultilinearSeries ℂ E F) (lam cR: ℝ) (hlam: 0 < lam) (hcR: 0 ≤ cR)
 (hzero: P 0 = 0) (hone: P 1 = 0)
 (hP: ∀ k, ‖P (k + 2)‖ ≤ cR * jetKernelOneStepMajorant k lam 1):
 ENNReal.ofReal lam⁻¹ ≤ P.radius
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelNonlinear_hasFPowerSeriesOnBall_of_scaled_operatorBounds`

```lean
theorem jetKernelNonlinear_hasFPowerSeriesOnBall_of_scaled_operatorBounds [CompleteSpace F]
 (P: FormalMultilinearSeries ℂ E F) (lam cR: ℝ) (hlam: 0 < lam) (hcR: 0 ≤ cR)
 (hzero: P 0 = 0) (hone: P 1 = 0)
 (hP: ∀ k, ‖P (k + 2)‖ ≤ cR * jetKernelOneStepMajorant k lam 1):
 HasFPowerSeriesOnBall P.sum P 0 (ENNReal.ofReal lam⁻¹)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelBranching_hasFDerivAt_of_scaled_operatorBounds`

```lean
theorem jetKernelBranching_hasFDerivAt_of_scaled_operatorBounds [CompleteSpace F]
 (B: (k: ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
 (lam cR: ℝ) (hlam: 0 < lam) (hcR: 0 < cR)
 (hB: ∀ k, ‖B k‖ ≤ cR * jetKernelOneStepMajorant k lam 1)
 (V: E) (hsmall: lam * ‖V‖ ≤ 1):
 ∃ L: E →L[ℂ] F, HasFDerivAt (fun x => ∑' k, B k (fun _ => x)) L V ∧
 ‖L‖ ≤ cR * (4 * lam * ‖V‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
