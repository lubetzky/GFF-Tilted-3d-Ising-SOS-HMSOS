-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeCompleteChart
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # Continuous coefficient evaluation in the actual Banach chart

This identifies Banach-valued normal sums with the
coefficientwise signed kernel sums used by the canonical recursion.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Evaluation at any unpinned coefficient is bounded in the full chart norm. -/
theorem jetKernelChart_evaluation_bound {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (n : ℕ) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : JetKernelTreeFiniteSpace p Q,
      ‖K.val.value (n + 2) a x‖ ≤ C * ‖K‖ := by
  let z : RGAnchoredPositionTuple (n + 1) := ⟨fun i => x i - x 0, sub_self _⟩
  let b : ℝ := Q.ρ ^ (n + 2) * Q.s ^ ((n + 2 : ℝ) / 2 - 2)
  let f : ℝ := ((n + 2).factorial : ℝ)⁻¹
  let w : ℝ := Q.s ^ jetWordOrder a * jetPositionWeight Q.κ Q.s z.val
  have hb : 0 < b := by dsimp [b]; exact mul_pos (pow_pos Q.rho_pos _) (Real.rpow_pos_of_pos Q.scale_pos _)
  have hf : 0 < f := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (n + 2))
  have hw : 0 < w := mul_pos (pow_pos Q.scale_pos _) (Real.exp_pos _)
  refine ⟨(b * f * w)⁻¹, (inv_pos.mpr (mul_pos (mul_pos hb hf) hw)).le, ?_⟩
  intro K
  have hc : ENNReal.ofReal (‖K.val.value (n + 2) a z.val‖ * w) ≤
      K.val.sectorNorm Q.κ Q.s (n + 1) a := by
    rw [K.val.sectorNorm_eq_at Q.κ Q.s (n + 1) a 0]
    simpa only [add_zero, w] using ENNReal.le_tsum (f := fun y : RGAnchoredPositionTuple (n + 1) =>
      ENNReal.ofReal (‖K.val.value (n + 2) a (fun j => y.val j + 0)‖ *
        (Q.s ^ jetWordOrder a * jetPositionWeight Q.κ Q.s y.val))) z
  have hfac : ENNReal.ofReal f = ((n + 2).factorial : ENNReal)⁻¹ := by
    dsimp [f]
    rw [ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < ((n + 2).factorial : ℝ) by
      exact_mod_cast Nat.factorial_pos (n + 2)), ENNReal.ofReal_natCast]
  have hd : ENNReal.ofReal f * K.val.sectorNorm Q.κ Q.s (n + 1) a ≤
      K.val.degreeNorm Q.κ Q.s n := by
    rw [hfac]
    exact mul_le_mul' le_rfl (ENNReal.le_tsum a)
  have hn : ENNReal.ofReal b * K.val.degreeNorm Q.κ Q.s n ≤
      K.val.normAt Q.κ Q.ρ Q.s := ENNReal.le_tsum (f := fun m : ℕ =>
        ENNReal.ofReal (Q.ρ ^ (m + 2) * Q.s ^ ((m + 2 : ℝ) / 2 - 2)) *
          K.val.degreeNorm Q.κ Q.s m) n
  have hh := (mul_le_mul' (le_rfl : ENNReal.ofReal b ≤ _) ((mul_le_mul' le_rfl hc).trans hd)).trans hn
  have he : ENNReal.ofReal b * (ENNReal.ofReal f *
      ENNReal.ofReal (‖K.val.value (n + 2) a z.val‖ * w)) =
      ENNReal.ofReal (b * f * w * ‖K.val.value (n + 2) a z.val‖) := by
    rw [← ENNReal.ofReal_mul hf.le, ← ENNReal.ofReal_mul hb.le]
    congr 1
    ring
  rw [he] at hh
  have hh' := ENNReal.toReal_mono K.property.2.ne hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hh'
  have ht := K.val.norm_translate (n + 2) a z.val (x 0)
  have hx : (fun j => z.val j + x 0) = x := by funext j; dsimp [z]; abel
  rw [hx] at ht
  rw [← ht] at hh'
  change b * f * w * ‖K.val.value (n + 2) a x‖ ≤ ‖K‖ at hh'
  exact (le_inv_mul_iff₀ (mul_pos (mul_pos hb hf) hw)).mpr hh'

/-- Actual coefficient evaluation, as a continuous complex linear map. -/
@[expose] noncomputable def jetKernelChartEvaluation {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (n : ℕ) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) : JetKernelTreeFiniteSpace p Q →L[ℂ] ℂ :=
  let ev : JetKernelTreeFiniteSpace p Q →ₗ[ℂ] ℂ :=
    { toFun K := K.val.value (n + 2) a x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  ev.mkContinuous (jetKernelChart_evaluation_bound Q n a x).choose
    (jetKernelChart_evaluation_bound Q n a x).choose_spec.2

/-- Normal Banach sums are exactly the existing signed kernel sums. -/
theorem jetKernelChart_tsum_kernel {p : Fin 2 → ℝ × ℝ} {I : Type*}
    (Q : JetKernelTreeNormParameters) (u : I → JetKernelTreeFiniteSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    (∑' i, u i).val = JetKernel.tsum (fun i => (u i).val) := by
  apply JetKernel.ext_value
  funext n a x
  rcases n with _ | _ | n
  · simp only [(u _).val.support 0 a (by omega),
      (∑' i, u i).val.support 0 a (by omega), JetKernel.tsum, tsum_zero]
  · simp only [(u _).val.support 1 a (by omega),
      (∑' i, u i).val.support 1 a (by omega), JetKernel.tsum, tsum_zero]
  · exact (jetKernelChartEvaluation Q n a x).map_tsum hu.of_norm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelChart_evaluation_bound`

```lean
theorem jetKernelChart_evaluation_bound {p: Fin 2 → ℝ × ℝ}
 (Q: JetKernelTreeNormParameters) (n: ℕ) (a: Fin (n + 2) → JetLeg)
 (x: Fin (n + 2) → ℤ × ℤ):
 ∃ C: ℝ, 0 ≤ C ∧ ∀ K: JetKernelTreeFiniteSpace p Q,
 ‖K.val.value (n + 2) a x‖ ≤ C * ‖K‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelChartEvaluation`

```lean
@[expose] noncomputable def jetKernelChartEvaluation {p: Fin 2 → ℝ × ℝ}
 (Q: JetKernelTreeNormParameters) (n: ℕ) (a: Fin (n + 2) → JetLeg)
 (x: Fin (n + 2) → ℤ × ℤ): JetKernelTreeFiniteSpace p Q →L[ℂ] ℂ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelChart_tsum_kernel`

```lean
theorem jetKernelChart_tsum_kernel {p: Fin 2 → ℝ × ℝ} {I: Type*}
 (Q: JetKernelTreeNormParameters) (u: I → JetKernelTreeFiniteSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 (∑' i, u i).val = JetKernel.tsum (fun i => (u i).val)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
