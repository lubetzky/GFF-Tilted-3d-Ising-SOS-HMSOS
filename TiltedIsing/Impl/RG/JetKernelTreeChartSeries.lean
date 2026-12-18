-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeCompleteChart
import Mathlib.Tactic

/-! # Kernel coefficients commute with Banach-valued normal series

Every coefficient is a continuous linear
functional on the full finite irrelevant chart. Thus its Banach sum is
exactly the previously defined coefficientwise signed kernel sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The strictly positive coefficient weight at its actual relative tuple. -/
@[expose] noncomputable def jetKernelTreeCoefficientWeight
    (Q : JetKernelTreeNormParameters) (n : ℕ) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) : ℝ :=
  (Q.ρ ^ (n + 2) * Q.s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ℝ)⁻¹ *
      (Q.s ^ jetWordOrder a * jetPositionWeight Q.κ Q.s (fun i => x i - x 0))

/-- Every fixed coefficient is bounded by the actual chart norm. -/
theorem jetKernelTreeFiniteSpace_coefficient_bound
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ)
    (K : JetKernelTreeFiniteSpace p Q) :
    ‖K.val.value (n + 2) a x‖ ≤ (jetKernelTreeCoefficientWeight Q n a x)⁻¹ * ‖K‖ := by
  let z : RGAnchoredPositionTuple (n + 1) := ⟨fun i => x i - x 0, sub_self _⟩
  let e := Q.ρ ^ (n + 2) * Q.s ^ ((n + 2 : ℝ) / 2 - 2)
  let w := Q.s ^ jetWordOrder a * jetPositionWeight Q.κ Q.s z.val
  have he : 0 < e := mul_pos (pow_pos Q.rho_pos _) (Real.rpow_pos_of_pos Q.scale_pos _)
  have hw : 0 < w := mul_pos (pow_pos Q.scale_pos _) (Real.exp_pos _)
  have hc : 0 < jetKernelTreeCoefficientWeight Q n a x := by
    change 0 < e * (Nat.factorial (n + 2) : ℝ)⁻¹ * w
    positivity
  have hsector : ENNReal.ofReal (‖K.val.value (n + 2) a x‖ * w) ≤
      K.val.sectorNorm Q.κ Q.s (n + 1) a := by
    rw [K.val.sectorNorm_eq_at Q.κ Q.s (n + 1) a (x 0)]
    have hx : (fun i => z.val i + x 0) = x := by funext i; dsimp [z]; abel
    simpa only [hx] using (ENNReal.le_tsum (f := fun y : RGAnchoredPositionTuple (n + 1) =>
      ENNReal.ofReal (‖K.val.value (n + 2) a (fun i => y.val i + x 0)‖ *
        (Q.s ^ jetWordOrder a * jetPositionWeight Q.κ Q.s y.val))) z)
  have hdegree : (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      K.val.sectorNorm Q.κ Q.s (n + 1) a ≤ K.val.degreeNorm Q.κ Q.s n :=
    mul_le_mul_right (ENNReal.le_tsum a) _
  have htotal : ENNReal.ofReal e * K.val.degreeNorm Q.κ Q.s n ≤
      K.val.normAt Q.κ Q.ρ Q.s :=
    ENNReal.le_tsum (f := fun j : ℕ =>
      ENNReal.ofReal (Q.ρ ^ (j + 2) * Q.s ^ ((j + 2 : ℝ) / 2 - 2)) *
        K.val.degreeNorm Q.κ Q.s j) n
  have hb := (mul_le_mul_right (mul_le_mul_right hsector
    ((Nat.factorial (n + 2) : ENNReal)⁻¹)) (ENNReal.ofReal e)).trans
      ((mul_le_mul_right hdegree (ENNReal.ofReal e)).trans htotal)
  have hf : (Nat.factorial (n + 2) : ENNReal)⁻¹ =
      ENNReal.ofReal ((Nat.factorial (n + 2) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [hf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul he.le] at hb
  have hr := ENNReal.toReal_mono K.property.2.ne hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  have hr' : jetKernelTreeCoefficientWeight Q n a x * ‖K.val.value (n + 2) a x‖ ≤ ‖K‖ := by
    change _ ≤ (K.val.normAt Q.κ Q.ρ Q.s).toReal
    dsimp only [jetKernelTreeCoefficientWeight]
    dsimp only [e, w, z] at hr
    nlinarith
  have hh : ‖K.val.value (n + 2) a x‖ ≤ ‖K‖ / jetKernelTreeCoefficientWeight Q n a x :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hr')
  simpa only [div_eq_mul_inv, mul_comm] using hh

/-- The actual coefficient, as a continuous complex linear functional. -/
@[expose] noncomputable def jetKernelTreeCoefficientCLM
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    JetKernelTreeFiniteSpace p Q →L[ℂ] ℂ :=
  ({ toFun := fun K => K.val.value (n + 2) a x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : JetKernelTreeFiniteSpace p Q →ₗ[ℂ] ℂ).mkContinuous
       (jetKernelTreeCoefficientWeight Q n a x)⁻¹
       (jetKernelTreeFiniteSpace_coefficient_bound Q n a x)

/-- The chart's genuine Banach sum has exactly the coefficientwise
signed sum. The family may be infinite in degree, range and arity. -/
theorem jetKernelTreeFiniteSpace_tsum_val
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {I : Type*} (u : I → JetKernelTreeFiniteSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    (∑' i, u i).val = JetKernel.tsum (fun i => (u i).val) := by
  apply JetKernel.ext_value
  funext n a x
  rcases n with _ | _ | n
  · simp [JetKernel.tsum, JetKernel.support, show ¬ (2 ≤ 0 ∧ Even 0 ∧
      InfraredBalancedLabels (fun i : Fin 0 => (a i).1)) from by omega]
  · have hz (K : JetKernel p) : K.value 1 a x = 0 := K.support 1 a (by omega) x
    simp only [JetKernel.tsum, hz, tsum_zero]
  · have hh := (jetKernelTreeCoefficientCLM Q n a x).map_tsum hu.of_norm
    exact hh

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeFiniteSpace_coefficient_bound`

```lean
theorem jetKernelTreeFiniteSpace_coefficient_bound
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 (n: ℕ) (a: Fin (n + 2) → JetLeg) (x: Fin (n + 2) → ℤ × ℤ)
 (K: JetKernelTreeFiniteSpace p Q):
 ‖K.val.value (n + 2) a x‖ ≤ (jetKernelTreeCoefficientWeight Q n a x)⁻¹ * ‖K‖
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeFiniteSpace_tsum_val`

```lean
theorem jetKernelTreeFiniteSpace_tsum_val
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {I: Type*} (u: I → JetKernelTreeFiniteSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 (∑' i, u i).val = JetKernel.tsum (fun i => (u i).val)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
