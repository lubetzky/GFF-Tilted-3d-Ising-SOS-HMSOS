-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointHistoryStep
import Mathlib.Tactic

/-! # Joint normalization of the constant-one carry

 This operator acts between the
distinct scale-s and scale-s/2 charts. The fixed reference transports
the whole irrelevant kernel; the remaining degree series
is analytic in operator norm.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Reference-normalized carry between the actual two scale charts. -/
@[expose] noncomputable def jetKernelReferenceCarryLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ) :
    JetKernelTreeFiniteSpace p Q →ₗ[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) where
  toFun K := ⟨K.val.normalize jetNormalizationReference,
    K.property.1.normalize _,
    (K.property.1.carry_bound jetNormalizationReference jetNormalizationReference_distance
      Q.κ Q.ρ Q.s hκ Q.rho_pos.le Q.scale_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top K.property.2)⟩
  map_add' K L := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (_ + _) = _ * _ + _ * _
    ring
  map_smul' c K := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (c * _) = c * (_ * _)
    ring

/-- The exact operator bound for the fixed reference carry. -/
theorem jetKernelReferenceCarryLinear_bound
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (K : JetKernelTreeFiniteSpace p Q) :
    ‖jetKernelReferenceCarryLinear p Q hκ K‖ ≤
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖K‖ := by
  have hh := K.property.1.carry_bound jetNormalizationReference jetNormalizationReference_distance
    Q.κ Q.ρ Q.s hκ Q.rho_pos.le Q.scale_pos
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.property.2.ne) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at ht
  exact ht

/-- Continuous reference carry, without a trimming cost. -/
@[expose] noncomputable def jetKernelReferenceCarry
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ) :
    JetKernelTreeFiniteSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  (jetKernelReferenceCarryLinear p Q hκ).mkContinuous _
    (jetKernelReferenceCarryLinear_bound p Q hκ)

/-- Carry with the normalization itself varying. -/
@[expose] noncomputable def jetKernelJointCarry
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (x : JetKernelTreeFiniteSpace p Q × ℂ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  jetKernelDegreeOperator p (jetKernelHalfNormParameters Q) (jetNormalizationReference / x.2)
    (jetKernelReferenceCarry p Q hκ x.1)

/-- Joint analyticity of the scale-changing carry. -/
theorem jetKernelJointCarry_analyticAt
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (K : JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96) :
    AnalyticAt ℂ (jetKernelJointCarry p Q hκ) (K, ζ) := by
  have hz : ζ ≠ 0 := by intro hz; rw [hz] at hζ; norm_num at hζ
  have hZ : AnalyticAt ℂ
      (fun x : JetKernelTreeFiniteSpace p Q × ℂ => jetNormalizationReference / x.2) (K, ζ) :=
    analyticAt_const.mul
      (((ContinuousLinearMap.snd ℂ (JetKernelTreeFiniteSpace p Q) ℂ).analyticAt (K, ζ)).inv hz)
  have hK := ((jetKernelReferenceCarry p Q hκ).analyticAt K).comp_of_eq
    ((ContinuousLinearMap.fst ℂ (JetKernelTreeFiniteSpace p Q) ℂ).analyticAt (K, ζ)) rfl
  exact (jetKernelDegreeScaling_analyticAt p (jetKernelHalfNormParameters Q)
    (jetNormalizationReference / ζ) (jetNormalizationReference_ratio_lt ζ hζ)
    (jetKernelReferenceCarry p Q hκ K)).comp_of_eq (hZ.prod hK) rfl

/-- The analytic carry is precisely the original degree normalization. -/
theorem jetKernelJointCarry_kernel
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (K : JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96) :
    (jetKernelJointCarry p Q hκ (K, ζ)).val = K.val.normalize ζ := by
  unfold jetKernelJointCarry
  rw [jetKernelDegreeOperator_kernel _ _ _ (jetNormalizationReference_ratio_lt ζ hζ)]
  exact K.val.normalize_reference_degreeMultiply jetNormalizationReference ζ
    (by norm_num [jetNormalizationReference])

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- The full step after exact local carry removal, in independent variables. -/
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryStep (ζ : ℂ)
    (x : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  jetKernelJointCarry p Q hκ.le (x.1.1, ζ + x.2) +
    S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ x

/-- Carry and contracted terms together are jointly analytic. -/
theorem JetKernelTreeShellControl.jointHistoryStep_analyticAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    AnalyticAt ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η) := by
  have hfst := (ContinuousLinearMap.fst ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  have hI := ((ContinuousLinearMap.fst ℂ (JetKernelTreeFiniteSpace p Q)
    JetFlowLocalVector).analyticAt (I, l)).comp_of_eq hfst rfl
  have hη := (ContinuousLinearMap.snd ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  have hcarry := (jetKernelJointCarry_analyticAt p Q hκ.le I (ζ + η) hζ).comp_of_eq
    (hI.prod (analyticAt_const.add hη)) rfl
  exact hcarry.add (S.jointHistoryNonlinear_analyticAt Q hκ D k hd hgram cR hcR htrim
    ζ I l η hζ hV)

/-- The full-step derivative is a joint derivative, including normalization. -/
theorem JetKernelTreeShellControl.jointHistoryStep_hasFDerivAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    HasFDerivAt (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ)
      (fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η))
      ((I, l), η) :=
  (S.jointHistoryStep_analyticAt Q hκ D k hd hgram cR hcR htrim ζ I l η hζ hV).differentiableAt.hasFDerivAt

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetKernelReferenceCarryLinear`

```lean
@[expose] noncomputable def jetKernelReferenceCarryLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ):
 JetKernelTreeFiniteSpace p Q →ₗ[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReferenceCarryLinear_bound`

```lean
theorem jetKernelReferenceCarryLinear_bound
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (K: JetKernelTreeFiniteSpace p Q):
 ‖jetKernelReferenceCarryLinear p Q hκ K‖ ≤
 (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖K‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReferenceCarry`

```lean
@[expose] noncomputable def jetKernelReferenceCarry
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ):
 JetKernelTreeFiniteSpace p Q →L[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelJointCarry`

```lean
@[expose] noncomputable def jetKernelJointCarry
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (x: JetKernelTreeFiniteSpace p Q × ℂ):
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelJointCarry_analyticAt`

```lean
theorem jetKernelJointCarry_analyticAt
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (K: JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96):
 AnalyticAt ℂ (jetKernelJointCarry p Q hκ) (K, ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelJointCarry_kernel`

```lean
theorem jetKernelJointCarry_kernel
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (K: JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96):
 (jetKernelJointCarry p Q hκ (K, ζ)).val = K.val.normalize ζ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryStep`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryStep (ζ : ℂ)
 (x: (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ):
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryStep_analyticAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_analyticAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 AnalyticAt ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryStep_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_hasFDerivAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 HasFDerivAt (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ)
 (fderiv ℂ (S.jointHistoryStep Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η))
 ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
