-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelChartEvaluation
public import TiltedIsing.Impl.RG.JetKernelTruncation
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Tactic

/-! # Normally convergent degree multipliers

Theorem 5.17 [`thm:conditional-renormalized-trees`]. A strict degree reserve makes
normalization jointly analytic with the kernel argument. The variable
below is a ratio of normalizations, after a fixed reference normalization
has been included in the concrete nonlinear map. Its modulus is less
than one. No estimate for normalization by a ratio of modulus less than
one on an unchanged chart is asserted.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Multiply each degree by its prescribed scalar, retaining all signs. -/
@[expose] noncomputable def JetKernel.degreeMultiply {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (b : ℕ → ℂ) : JetKernel p where
  value n a x := b (n / 2) * K.value n a x
  antisymmetric n a x π := by rw [K.antisymmetric]; ring
  support n a h x := by rw [K.support n a h x, mul_zero]
  translate n a x z := by rw [K.translate]; ring

/-- Degree multipliers preserve irrelevant support. -/
theorem JetKernel.IsIrrelevant.degreeMultiply {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (b : ℕ → ℂ) :
    (K.degreeMultiply b).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x; simp only [JetKernel.degreeMultiply, hK.1 a ha x, mul_zero]
  · intro a ha x; simp only [JetKernel.degreeMultiply, hK.2.1 a ha x, mul_zero]
  · intro a ha x; simp only [JetKernel.degreeMultiply, hK.2.2 a ha x, mul_zero]

/-- A bounded degree multiplier is bounded on the complete chart. -/
theorem JetKernel.degreeMultiply_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (b : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ‖b n‖ ≤ C) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (K.degreeMultiply b).normAt κ ρ s ≤ ENNReal.ofReal C * K.normAt κ ρ s := by
  rw [(K.degreeMultiply b).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  have hw : 0 ≤ s ^ jetWordOrder j.2.1 * jetPositionWeight κ s j.2.2.val := by
    exact mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb ((j.1 + 2) / 2)) (norm_nonneg
      (K.value (j.1 + 2) j.2.1 j.2.2.val))) hw
  simp only [JetKernel.coefficientNormMass, JetKernel.degreeMultiply, norm_mul]
  have hh' := ENNReal.ofReal_le_ofReal hh
  rw [mul_assoc C, ENNReal.ofReal_mul hC] at hh'
  have ht := mul_le_mul_left (mul_le_mul_left hh'
    ((j.1 + 2).factorial : ENNReal)⁻¹)
      (ENNReal.ofReal (ρ ^ (j.1 + 2) * s ^ ((j.1 + 2 : ℝ) / 2 - 2)))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht

/-- Projection onto one field-pair degree on the entire Banach chart. -/
@[expose] noncomputable def jetKernelDegreeProjectionLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (d : ℕ) :
    JetKernelTreeFiniteSpace p Q →ₗ[ℂ] JetKernelTreeFiniteSpace p Q where
  toFun K := ⟨K.val.degreeMultiply (fun n => if n = d then 1 else 0),
    K.property.1.degreeMultiply _, by
      have hh := K.val.degreeMultiply_normAt_le (fun n => if n = d then 1 else 0)
        1 (by norm_num) (by intro n; split_ifs <;> norm_num)
        Q.κ Q.ρ Q.s Q.scale_pos.le
      simp only [ENNReal.ofReal_one, one_mul] at hh
      exact hh.trans_lt K.property.2⟩
  map_add' K L := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (_ + _) = _ * _ + _ * _
    ring
  map_smul' c K := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (c * _) = c * (_ * _)
    ring

/-- Every degree projection has operator norm at most one. -/
theorem jetKernelDegreeProjectionLinear_bound
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (d : ℕ)
    (K : JetKernelTreeFiniteSpace p Q) :
    ‖jetKernelDegreeProjectionLinear p Q d K‖ ≤ ‖K‖ := by
  change ((K.val.degreeMultiply (fun n => if n = d then 1 else 0)).normAt
    Q.κ Q.ρ Q.s).toReal ≤ (K.val.normAt Q.κ Q.ρ Q.s).toReal
  apply ENNReal.toReal_mono K.property.2.ne
  have hh := K.val.degreeMultiply_normAt_le (fun n => if n = d then 1 else 0)
    1 (by norm_num) (by intro n; split_ifs <;> norm_num)
    Q.κ Q.ρ Q.s Q.scale_pos.le
  simpa only [ENNReal.ofReal_one, one_mul] using hh

/-- Continuous projection retaining exactly degree 2d. -/
@[expose] noncomputable def jetKernelDegreeProjection
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (d : ℕ) :
    JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q :=
  (jetKernelDegreeProjectionLinear p Q d).mkContinuous 1 (by
    intro K; simpa only [one_mul] using jetKernelDegreeProjectionLinear_bound p Q d K)

/-- Uniform operator bound, including the zero degree. -/
theorem jetKernelDegreeProjection_norm_le
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (d : ℕ) :
    ‖jetKernelDegreeProjection p Q d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro K
  change ‖jetKernelDegreeProjectionLinear p Q d K‖ ≤ 1 * ‖K‖
  simpa only [one_mul] using jetKernelDegreeProjectionLinear_bound p Q d K

/-- Operator-valued degree series, convergent normally for norm z < 1. -/
@[expose] noncomputable def jetKernelDegreeOperatorSeries
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    FormalMultilinearSeries ℂ ℂ
      (JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q) :=
  fun d => (ContinuousMultilinearMap.mkPiAlgebraFin ℂ d ℂ).smulRight
    (jetKernelDegreeProjection p Q d)

/-- The degree reserve supplies a unit radius in operator norm. -/
theorem jetKernelDegreeOperatorSeries_radius_ge_one
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    1 ≤ (jetKernelDegreeOperatorSeries p Q).radius := by
  apply (jetKernelDegreeOperatorSeries p Q).le_radius_of_bound (r := 1) 1
  intro d
  simpa only [jetKernelDegreeOperatorSeries, ContinuousMultilinearMap.norm_smulRight,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, NNReal.coe_one, one_pow, mul_one] using
      jetKernelDegreeProjection_norm_le p Q d

/-- The complete operator series, with its actual Banach-valued sum. -/
@[expose] noncomputable def jetKernelDegreeOperator
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (z : ℂ) :=
  (jetKernelDegreeOperatorSeries p Q).sum z

/-- Joint analyticity of degree scaling and the full kernel variable. -/
theorem jetKernelDegreeOperator_analyticAt
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (jetKernelDegreeOperator p Q) z := by
  have hr := jetKernelDegreeOperatorSeries_radius_ge_one p Q
  have hf := ((jetKernelDegreeOperatorSeries p Q).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num : (0 : ENNReal) < 1) hr)).mono (by norm_num) hr
  apply hf.analyticAt_of_mem
  simpa only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm,
    ENNReal.coe_lt_one_iff] using (show ‖z‖₊ < 1 from hz)

/-- The power-series operator acts by exactly z to the field-pair degree. -/
theorem jetKernelDegreeOperator_kernel
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (z : ℂ) (hz : ‖z‖ < 1) (K : JetKernelTreeFiniteSpace p Q) :
    (jetKernelDegreeOperator p Q z K).val = K.val.degreeMultiply (fun d => z ^ d) := by
  have hs : Summable (fun d => ‖z ^ d • jetKernelDegreeProjection p Q d‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro d
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (jetKernelDegreeProjection_norm_le p Q d)
      (pow_nonneg (norm_nonneg z) _)).trans_eq (mul_one _)
  have he : jetKernelDegreeOperator p Q z = ∑' d, z ^ d • jetKernelDegreeProjection p Q d := by
    apply tsum_congr
    intro d
    simp [jetKernelDegreeOperatorSeries]
  rw [he]
  have hev := (ContinuousLinearMap.apply ℂ (JetKernelTreeFiniteSpace p Q) K).map_tsum hs.of_norm
  change ((ContinuousLinearMap.apply ℂ (JetKernelTreeFiniteSpace p Q) K)
    (∑' d, z ^ d • jetKernelDegreeProjection p Q d)).val = _
  rw [hev]
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply]
  have hsK : Summable (fun d => ‖z ^ d • jetKernelDegreeProjection p Q d K‖) := by
    apply (hs.mul_right ‖K‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro d
    exact (z ^ d • jetKernelDegreeProjection p Q d).le_opNorm K
  rw [jetKernelChart_tsum_kernel Q _ hsK]
  apply JetKernel.ext_value
  funext n a x
  change (∑' d, z ^ d * ((if n / 2 = d then 1 else 0) * K.val.value n a x)) = _
  rw [tsum_eq_single (n / 2)]
  · simp [JetKernel.degreeMultiply]
  · intro d hd
    simp [Ne.symm hd]

/-- Evaluation preserves the operator series' joint analyticity. -/
theorem jetKernelDegreeScaling_analyticAt
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (z : ℂ) (hz : ‖z‖ < 1) (K : JetKernelTreeFiniteSpace p Q) :
    AnalyticAt ℂ (fun x : ℂ × JetKernelTreeFiniteSpace p Q =>
      jetKernelDegreeOperator p Q x.1 x.2) (z, K) := by
  have hop := (jetKernelDegreeOperator_analyticAt p Q z hz).comp
    ((ContinuousLinearMap.fst ℂ ℂ (JetKernelTreeFiniteSpace p Q)).analyticAt (z, K))
  have hK := (ContinuousLinearMap.snd ℂ ℂ (JetKernelTreeFiniteSpace p Q)).analyticAt (z, K)
  exact ((ContinuousLinearMap.apply ℂ (JetKernelTreeFiniteSpace p Q)).flip.analyticAt_bilinear
    (jetKernelDegreeOperator p Q z, K)).comp_of_eq (hop.prod hK) rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernel.degreeMultiply`

```lean
@[expose] noncomputable def JetKernel.degreeMultiply {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (b: ℕ → ℂ): JetKernel p
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.IsIrrelevant.degreeMultiply`

```lean
theorem JetKernel.IsIrrelevant.degreeMultiply {p: Fin 2 → ℝ × ℝ}
 {K: JetKernel p} (hK: K.IsIrrelevant) (b: ℕ → ℂ):
 (K.degreeMultiply b).IsIrrelevant
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.degreeMultiply_normAt_le`

```lean
theorem JetKernel.degreeMultiply_normAt_le {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (b: ℕ → ℂ) (C: ℝ) (hC: 0 ≤ C)
 (hb: ∀ n, ‖b n‖ ≤ C) (κ ρ s: ℝ) (hs: 0 ≤ s):
 (K.degreeMultiply b).normAt κ ρ s ≤ ENNReal.ofReal C * K.normAt κ ρ s
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeProjectionLinear`

```lean
@[expose] noncomputable def jetKernelDegreeProjectionLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (d: ℕ):
 JetKernelTreeFiniteSpace p Q →ₗ[ℂ] JetKernelTreeFiniteSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeProjectionLinear_bound`

```lean
theorem jetKernelDegreeProjectionLinear_bound
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (d: ℕ)
 (K: JetKernelTreeFiniteSpace p Q):
 ‖jetKernelDegreeProjectionLinear p Q d K‖ ≤ ‖K‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeProjection`

```lean
@[expose] noncomputable def jetKernelDegreeProjection
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (d: ℕ):
 JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeProjection_norm_le`

```lean
theorem jetKernelDegreeProjection_norm_le
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (d: ℕ):
 ‖jetKernelDegreeProjection p Q d‖ ≤ 1
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeOperatorSeries`

```lean
@[expose] noncomputable def jetKernelDegreeOperatorSeries
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 FormalMultilinearSeries ℂ ℂ
 (JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeOperatorSeries_radius_ge_one`

```lean
theorem jetKernelDegreeOperatorSeries_radius_ge_one
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 1 ≤ (jetKernelDegreeOperatorSeries p Q).radius
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeOperator`

```lean
@[expose] noncomputable def jetKernelDegreeOperator
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (z: ℂ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeOperator_analyticAt`

```lean
theorem jetKernelDegreeOperator_analyticAt
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (z: ℂ) (hz: ‖z‖ < 1):
 AnalyticAt ℂ (jetKernelDegreeOperator p Q) z
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeOperator_kernel`

```lean
theorem jetKernelDegreeOperator_kernel
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (z: ℂ) (hz: ‖z‖ < 1) (K: JetKernelTreeFiniteSpace p Q):
 (jetKernelDegreeOperator p Q z K).val = K.val.degreeMultiply (fun d => z ^ d)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelDegreeScaling_analyticAt`

```lean
theorem jetKernelDegreeScaling_analyticAt
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (z: ℂ) (hz: ‖z‖ < 1) (K: JetKernelTreeFiniteSpace p Q):
 AnalyticAt ℂ (fun x: ℂ × JetKernelTreeFiniteSpace p Q =>
 jetKernelDegreeOperator p Q x.1 x.2) (z, K)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
