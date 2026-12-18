-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelReadoutMultilinear
public import TiltedIsing.Impl.RG.JetKernelInputEvaluation
public import TiltedIsing.Impl.RG.JetKernelConcreteSelf
import Mathlib.Tactic

/-! # Normally convergent untrimmed canonical data
 The full output Banach space retains
the local coefficients needed by beta readout. The norm comparison from
the pretrim norm costs one. These are the actual canonical data before
sampling Taylor trimming.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 ≤ Q.κ) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)

/-- One normalized canonical branching datum without trimming. -/
@[expose] noncomputable def JetKernelTreeShellControl.vertexUntrimmedContinuous
    {r : ℕ} (hr : 1 ≤ r) (d : JetKernelOneStepColorDatum (r + 1)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelUntrimmedContinuous_of_pretrimBound Q hκ (S.vertexNormalized Q d ζ)
    (jetKernelDatumConstant r c₁ cΓ) (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)
    (S.vertexNormalized_pretrim_le Q hr d ε ζ hε hζ hreserve)

/-- The full raw datum family retains the summed mass. -/
theorem JetKernelTreeShellControl.vertexUntrimmedContinuous_sum_norm_le
    {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (∑' d, ENNReal.ofReal
      ‖S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr d v‖) ≤
      ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ * ∏ i, ‖v i‖) := by
  let M := fun d : JetKernelOneStepColorDatum (r + 1) => S.vertexNormalized Q d ζ
  have hnorm (d : JetKernelOneStepColorDatum (r + 1)) :
      ENNReal.ofReal ‖S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr d v‖ ≤
        (M d v).pretrimNorm Q.κ Q.ρ Q.s := by
    rw [← jetKernelFiniteInputSpace_norm_eq]
    exact (M d v).normAt_half_le_pretrimNorm Q.κ Q.ρ Q.s hκ Q.scale_pos.le
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).1
    (r + 1) (by omega) (fun i => (v i).val)
  have hA' : (∑' d : JetKernelOneStepColorDatum (r + 1), (M d v).pretrimNorm Q.κ Q.ρ Q.s) ≤
      ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ) * ∏ i, ENNReal.ofReal ‖v i‖ := by
    simp_rw [M, S.vertexNormalized_apply Q, jetKernelFiniteInputSpace_norm_eq] at *
    simpa only [jetKernelDatumConstant, Nat.add_sub_cancel] using hA
  refine (ENNReal.tsum_le_tsum hnorm).trans (hA'.trans_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)]

/-- The genuine full homogeneous coefficient, summed before readout. -/
@[expose] noncomputable def JetKernelTreeShellControl.homogeneousUntrimmedContinuous
    {r : ℕ} (hr : 1 ≤ r) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelDatumSumContinuous_of_normBound
    (S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr)
    (jetKernelDatumConstant r c₁ cΓ) (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)
    (S.vertexUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve hr)

/-- One contracted unary datum, lifted without discarding its local part. -/
@[expose] noncomputable def JetKernelTreeShellControl.selfDatumUntrimmedContinuous
    (d : JetKernelOneStepCanonicalSelfIndex) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelUntrimmedContinuous_of_pretrimBound Q hκ (S.vertexNormalized Q d.datum ζ)
    (jetKernelSelfConstant cΓ Q.ρ) (by
      try dsimp only [jetKernelSelfConstant]
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      positivity)
    (S.selfNormalized_pretrim_le Q ε ζ hε hζ hreserve d)

/-- The raw self family is normally summable with its unary bound. -/
theorem JetKernelTreeShellControl.selfDatumUntrimmedContinuous_sum_norm_le
    (v : Fin 1 → JetKernelFiniteInputSpace p Q) :
    (∑' d, ENNReal.ofReal
      ‖S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve d v‖) ≤
      ENNReal.ofReal (jetKernelSelfConstant cΓ Q.ρ * ∏ i, ‖v i‖) := by
  have hv : v = fun _ => v 0 := by funext i; rw [Fin.eq_zero i]
  rw [hv]
  simp only [Fin.prod_univ_one]
  have hnorm (d : JetKernelOneStepCanonicalSelfIndex) :
      ENNReal.ofReal ‖S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve d (fun _ => v 0)‖ ≤
        ((JetKernel.oneStepCanonicalSelf g d (v 0).val).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s := by
    rw [← jetKernelFiniteInputSpace_norm_eq]
    change (S.vertexNormalized Q d.datum ζ (fun _ => v 0)).normAt Q.κ Q.ρ (Q.s / 2) ≤ _
    rw [S.vertexNormalized_unary_apply Q d.datum ζ (v 0)]
    exact ((JetKernel.oneStepCanonicalSelf g d (v 0).val).normalize ζ).normAt_half_le_pretrimNorm Q.κ Q.ρ Q.s hκ Q.scale_pos.le
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).2 (v 0).val
  refine (ENNReal.tsum_le_tsum hnorm).trans (hA.trans_eq ?_)
  rw [jetKernelFiniteInputSpace_norm_eq, ← ENNReal.ofReal_mul (by
    try dsimp only [jetKernelSelfConstant]
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity)]
  rfl

/-- The complete self coefficient as a continuous linear map on full outputs. -/
@[expose] noncomputable def JetKernelTreeShellControl.selfUntrimmedLinear :
    JetKernelFiniteInputSpace p Q →L[ℂ]
      JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q) :=
  (ContinuousMultilinearMap.ofSubsingleton ℂ _ _ (0 : Fin 1)).symm
    (jetKernelDatumSumContinuous_of_normBound
      (S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve)
      (jetKernelSelfConstant cΓ Q.ρ) (by
        try dsimp only [jetKernelSelfConstant]
        have hh := jetKernelOneStep_le_self_constant 0
        norm_num at hh
        positivity)
      (S.selfDatumUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve))

/-- The normal raw homogeneous sum obeys the operator-norm bound. -/
theorem JetKernelTreeShellControl.homogeneousUntrimmedContinuous_norm_le
    {r : ℕ} (hr : 1 ≤ r) :
    ‖S.homogeneousUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr‖ ≤
      jetKernelDatumConstant r c₁ cΓ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · unfold jetKernelDatumConstant
    have := S.line_pos
    have := S.gram_pos
    positivity
  · intro v
    exact jetKernelDatumSum_norm_le_of_normBound _ _ (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity)
      (S.vertexUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve hr) v

/-- The raw homogeneous sum is the canonical signed datum sum. -/
theorem JetKernelTreeShellControl.homogeneousUntrimmedContinuous_kernel
    {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (S.homogeneousUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr v).val =
      JetKernel.tsum (fun d : JetKernelOneStepColorDatum (r + 1) =>
        ((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
          ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) := by
  let T := S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr
  have hs := jetKernelDatum_summable_of_sum_norm_le T (jetKernelDatumConstant r c₁ cΓ)
    (S.vertexUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve hr) v
  change (∑' d, T d v).val = _
  rw [jetKernelInputChart_tsum_kernel (jetKernelHalfNormParameters Q) _ hs]
  rfl

/-- The raw unary operator has the same constant as the datum estimate. -/
theorem JetKernelTreeShellControl.selfUntrimmedLinear_norm_le :
    ‖S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve‖ ≤ jetKernelSelfConstant cΓ Q.ρ := by
  have hC : 0 ≤ jetKernelSelfConstant cΓ Q.ρ := by
    try dsimp only [jetKernelSelfConstant]
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro V
  have hb := jetKernelDatumSum_norm_le_of_normBound
    (S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve)
    (jetKernelSelfConstant cΓ Q.ρ) hC
    (S.selfDatumUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve)
    (fun _ : Fin 1 => V)
  simpa only [JetKernelTreeShellControl.selfUntrimmedLinear,
    ContinuousMultilinearMap.ofSubsingleton_symm_apply_apply,
    jetKernelDatumSumContinuous_of_normBound, MultilinearMap.coe_mkContinuous,
    Fin.prod_univ_one] using hb

/-- The raw unary operator is exactly the contracted canonical self part. -/
theorem JetKernelTreeShellControl.selfUntrimmedLinear_kernel
    (V : JetKernelFiniteInputSpace p Q) :
    (S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve V).val =
      ((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ := by
  let T := S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve
  have hs := jetKernelDatum_summable_of_sum_norm_le T (jetKernelSelfConstant cΓ Q.ρ)
    (S.selfDatumUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve) (fun _ => V)
  change (∑' d, T d (fun _ => V)).val = _
  rw [jetKernelInputChart_tsum_kernel (jetKernelHalfNormParameters Q) _ hs]
  change JetKernel.tsum _ = (JetKernel.tsum _).normalize ζ
  rw [JetKernel.normalize_tsum]
  apply congrArg JetKernel.tsum
  funext d
  change S.vertexNormalized Q d.datum ζ (fun _ => V) = _
  exact S.vertexNormalized_unary_apply Q d.datum ζ V

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernelTreeShellControl.vertexUntrimmedContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.vertexUntrimmedContinuous
 {r: ℕ} (hr: 1 ≤ r) (d: JetKernelOneStepColorDatum (r + 1)):
 ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.vertexUntrimmedContinuous_sum_norm_le`

```lean
theorem JetKernelTreeShellControl.vertexUntrimmedContinuous_sum_norm_le
 {r: ℕ} (hr: 1 ≤ r) (v: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (∑' d, ENNReal.ofReal
 ‖S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr d v‖) ≤
 ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ * ∏ i, ‖v i‖)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.homogeneousUntrimmedContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.homogeneousUntrimmedContinuous
 {r: ℕ} (hr: 1 ≤ r):
 ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.selfDatumUntrimmedContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.selfDatumUntrimmedContinuous
 (d: JetKernelOneStepCanonicalSelfIndex):
 ContinuousMultilinearMap ℂ (fun _ : Fin 1 => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.selfDatumUntrimmedContinuous_sum_norm_le`

```lean
theorem JetKernelTreeShellControl.selfDatumUntrimmedContinuous_sum_norm_le
 (v: Fin 1 → JetKernelFiniteInputSpace p Q):
 (∑' d, ENNReal.ofReal
 ‖S.selfDatumUntrimmedContinuous Q hκ ε ζ hε hζ hreserve d v‖) ≤
 ENNReal.ofReal (jetKernelSelfConstant cΓ Q.ρ * ∏ i, ‖v i‖)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.selfUntrimmedLinear`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.selfUntrimmedLinear:
 JetKernelFiniteInputSpace p Q →L[ℂ]
 JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.homogeneousUntrimmedContinuous_norm_le`

```lean
theorem JetKernelTreeShellControl.homogeneousUntrimmedContinuous_norm_le
 {r: ℕ} (hr: 1 ≤ r):
 ‖S.homogeneousUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr‖ ≤
 jetKernelDatumConstant r c₁ cΓ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.homogeneousUntrimmedContinuous_kernel`

```lean
theorem JetKernelTreeShellControl.homogeneousUntrimmedContinuous_kernel
 {r: ℕ} (hr: 1 ≤ r) (v: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (S.homogeneousUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr v).val =
 JetKernel.tsum (fun d: JetKernelOneStepColorDatum (r + 1) =>
 ((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.selfUntrimmedLinear_norm_le`

```lean
theorem JetKernelTreeShellControl.selfUntrimmedLinear_norm_le:
 ‖S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve‖ ≤ jetKernelSelfConstant cΓ Q.ρ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.selfUntrimmedLinear_kernel`

```lean
theorem JetKernelTreeShellControl.selfUntrimmedLinear_kernel
 (V: JetKernelFiniteInputSpace p Q):
 (S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve V).val =
 ((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
