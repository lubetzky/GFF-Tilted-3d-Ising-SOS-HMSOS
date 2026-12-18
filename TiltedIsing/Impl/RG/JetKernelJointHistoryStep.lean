-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointNonlinear
public import TiltedIsing.Impl.RG.JetKernelLocalInputChart
public import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Joint local, irrelevant and normalization directions

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The actual map below is
`(I,l,η) ↦ trim(normalize(ζ+η)(self(Loc l+I)+branch(Loc l+I)))`.
The reference value `95/96` keeps a fixed degree reserve on every
strictly smaller prescribed-history polydisc.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A fixed reference on the boundary of the larger normalization disc. -/
@[expose] noncomputable def jetNormalizationReference : ℂ := (95 / 96 : ℝ)

/-- The reference is an admissible near-unit normalization. -/
theorem jetNormalizationReference_distance :
    ‖jetNormalizationReference - 1‖ ≤ (1 / 96 : ℝ) := by
  rw [jetNormalizationReference, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real]
  norm_num

/-- Every interior normalization retains a strict reference degree reserve. -/
theorem jetNormalizationReference_ratio_lt (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96) :
    ‖jetNormalizationReference / ζ‖ < 1 := by
  have hrev := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hrev
  have hz : (95 / 96 : ℝ) < ‖ζ‖ := by linarith
  rw [norm_div, jetNormalizationReference, Complex.norm_real]
  norm_num
  exact (div_lt_one (by linarith : 0 < ‖ζ‖)).mpr hz

/-- The standard Gram reserve suffices at the fixed reference. -/
theorem jetNormalizationReference_reserve (cΓ ρ : ℝ)
    (hgram : 4 * (Real.sqrt cΓ / ρ) ≤ 0.09) :
    (2 * ‖jetNormalizationReference‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
  have hh := jetSharp_normalization_reserve jetNormalizationReference jetNormalizationReference_distance
  linarith

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- The contracted step with all three variable blocks independent. -/
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryNonlinear (ζ : ℂ)
    (x : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  S.jointNonlinearMap Q hκ D k hd (1 / 96) jetNormalizationReference (by norm_num)
    jetNormalizationReference_distance (jetNormalizationReference_reserve cΓ Q.ρ hgram)
    cR hcR htrim (jetKernelFlowInputChart p Q x.1, ζ + x.2)

/-- Joint analyticity on the actual local-plus-irrelevant input. -/
theorem JetKernelTreeShellControl.jointHistoryNonlinear_analyticAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    AnalyticAt ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η) := by
  have hz : ζ + η ≠ 0 := by
    intro hh
    rw [hh] at hζ
    norm_num at hζ
  have hN := S.jointNonlinearMap_analyticAt Q hκ D k hd (1 / 96) jetNormalizationReference
    (by norm_num) jetNormalizationReference_distance
    (jetNormalizationReference_reserve cΓ Q.ρ hgram) cR hcR htrim
    (jetKernelFlowInputChart p Q (I, l)) (ζ + η) hz
    (jetNormalizationReference_ratio_lt (ζ + η) hζ) hV
  have hin := (jetKernelFlowInputChart p Q).analyticAt (I, l)
  have hfst := (ContinuousLinearMap.fst ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  have hsnd := (ContinuousLinearMap.snd ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  exact hN.comp_of_eq ((hin.comp_of_eq hfst rfl).prod (analyticAt_const.add hsnd)) rfl

/-- The requested joint Fréchet derivative includes the η direction. -/
theorem JetKernelTreeShellControl.jointHistoryNonlinear_hasFDerivAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    HasFDerivAt (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ)
      (fderiv ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η))
      ((I, l), η) :=
  (S.jointHistoryNonlinear_analyticAt Q hκ D k hd hgram cR hcR htrim ζ I l η hζ hV).differentiableAt.hasFDerivAt

/-- The joint chart map has the exact canonical contracted-step semantics. -/
theorem JetKernelTreeShellControl.jointHistoryNonlinear_kernel
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1) :
    let V := I.val.add (JetKernel.localize p Q.s (jetFlowLocalDecode l))
    (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ ((I, l), η)).val =
      ((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V).normalize (ζ + η)).trim D k).add
        ((((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V).normalize (ζ + η)).trim D k) := by
  exact S.jointNonlinearMap_kernel Q hκ D k hd (1 / 96) jetNormalizationReference
    (by norm_num) jetNormalizationReference_distance
    (jetNormalizationReference_reserve cΓ Q.ρ hgram) cR hcR htrim
    (by norm_num [jetNormalizationReference]) _ _
    (jetNormalizationReference_ratio_lt (ζ + η) hζ) hsmall

/-- All mixed local/normalization second derivatives exist in the same
Banach chart; quantitative short memory remains a separate estimate. -/
theorem JetKernelTreeShellControl.jointHistoryNonlinear_fderiv_differentiableAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    DifferentiableAt ℂ
      (fderiv ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ)) ((I, l), η) :=
  (S.jointHistoryNonlinear_analyticAt Q hκ D k hd hgram cR hcR htrim ζ I l η hζ hV).fderiv.differentiableAt

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetNormalizationReference`

```lean
@[expose] noncomputable def jetNormalizationReference: ℂ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetNormalizationReference_distance`

```lean
theorem jetNormalizationReference_distance:
 ‖jetNormalizationReference - 1‖ ≤ (1 / 96 : ℝ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetNormalizationReference_ratio_lt`

```lean
theorem jetNormalizationReference_ratio_lt (ζ : ℂ) (hζ : ‖ζ - 1‖ < 1 / 96):
 ‖jetNormalizationReference / ζ‖ < 1
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetNormalizationReference_reserve`

```lean
theorem jetNormalizationReference_reserve (cΓ ρ : ℝ)
 (hgram: 4 * (Real.sqrt cΓ / ρ) ≤ 0.09):
 (2 * ‖jetNormalizationReference‖) ^ (-(1 / 2 : ℝ)) +
 4 * (Real.sqrt cΓ / ρ) ≤ 1
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryNonlinear`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryNonlinear (ζ : ℂ)
 (x: (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ):
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryNonlinear_analyticAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryNonlinear_analyticAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 AnalyticAt ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryNonlinear_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryNonlinear_hasFDerivAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 HasFDerivAt (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ)
 (fderiv ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ) ((I, l), η))
 ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryNonlinear_kernel`

```lean
theorem JetKernelTreeShellControl.jointHistoryNonlinear_kernel
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1):
 let V
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryNonlinear_fderiv_differentiableAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryNonlinear_fderiv_differentiableAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 DifferentiableAt ℂ
 (fderiv ℂ (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR htrim ζ)) ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
