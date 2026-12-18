-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelBetaFrechet
public import TiltedIsing.Impl.RG.JetKernelJointHistoryStep
import Mathlib.Tactic

/-! # Joint normalization of the beta readout

 Only degree two and four enter the readout,
so their normalization is an exact finite polynomial in the inverse
ratio. Its composition with the actual untrimmed nonlinear series
retains the full joint history dependence.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Exact normalization in the seven source readout coordinates. -/
@[expose] noncomputable def jetFlowLocalNormalize (ζ : ℂ) (l : JetFlowLocalVector) :
    JetFlowLocalVector := (ζ⁻¹ • l.1, ζ⁻¹ • l.2.1, ζ⁻¹ ^ 2 * l.2.2)

/-- The actual symbol-jet readout transforms with its exact degree factors. -/
theorem JetKernel.localReadout_normalize {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (ζ : ℂ) (s : ℝ) :
    jetFlowLocalEncode ((K.normalize ζ).localReadout s) =
      jetFlowLocalNormalize ζ (jetFlowLocalEncode (K.localReadout s)) := by
  apply Prod.ext
  · funext w
    change (K.normalize ζ).symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ) = _
    rw [K.symbol_normalize]
    change ζ⁻¹ ^ (2 / 2) * _ / (s : ℂ) = ζ⁻¹ * (_ / (s : ℂ))
    norm_num
    ring
  · apply Prod.ext
    · funext w a
      change deriv (fun t : ℝ => (K.normalize ζ).symbol 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) 0 = _
      simp_rw [K.symbol_normalize]
      simp only [show (1 + 1) / 2 = 1 by omega, pow_one]
      change deriv (fun t : ℝ => ζ⁻¹ * K.symbol 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) 0 =
          ζ⁻¹ * deriv (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w)
            (fun _ => t • jetMomentumBasis a)) 0
      exact deriv_const_mul_field (ζ⁻¹)
    · exact K.symbol_normalize ζ 3 id 0

/-- Finite-degree normalization is jointly analytic away from zero. -/
theorem jetFlowLocalNormalize_analyticAt (l : JetFlowLocalVector) (ζ : ℂ) (hζ : ζ ≠ 0) :
    AnalyticAt ℂ (fun x : JetFlowLocalVector × ℂ => jetFlowLocalNormalize x.2 x.1) (l, ζ) := by
  unfold jetFlowLocalNormalize
  have hf := (ContinuousLinearMap.fst ℂ JetFlowLocalVector ℂ).analyticAt (l, ζ)
  have hs := (ContinuousLinearMap.snd ℂ JetFlowLocalVector ℂ).analyticAt (l, ζ)
  have hi := hs.inv hζ
  have hn := ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ)
    ((Fin 2 → Fin 2 → ℂ) × ℂ)).analyticAt l).comp_of_eq hf rfl
  have htail := ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ)
    ((Fin 2 → Fin 2 → ℂ) × ℂ)).analyticAt l).comp_of_eq hf rfl
  have hv := ((ContinuousLinearMap.fst ℂ (Fin 2 → Fin 2 → ℂ) ℂ).analyticAt l.2).comp_of_eq htail rfl
  have hq := ((ContinuousLinearMap.snd ℂ (Fin 2 → Fin 2 → ℂ) ℂ).analyticAt l.2).comp_of_eq htail rfl
  exact (hi.smul hn).prod ((hi.smul hv).prod ((hi.pow 2).mul hq))

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (CL : ℝ) (hCL : 0 ≤ CL)
  (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
    ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))

/-- Joint beta map, using the actual raw series at reference normalization one. -/
@[expose] noncomputable def JetKernelTreeShellControl.jointBetaReadoutMap
    (x : JetKernelFiniteInputSpace p Q × ℂ) : JetFlowLocalVector :=
  jetFlowLocalNormalize x.2
    (S.betaReadoutMap Q hκ 0 1 (by norm_num) (by norm_num)
      (by simpa only [norm_one, mul_one] using hreserve) CL hCL hbound x.1)

/-- Joint analyticity of the actual beta readout in input and normalization. -/
theorem JetKernelTreeShellControl.jointBetaReadoutMap_analyticAt
    (V : JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hV : ‖V‖ < (c₁ / cΓ)⁻¹) :
    AnalyticAt ℂ (S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound) (V, ζ) := by
  have hr := S.untrimmedNonlinear_hasFPowerSeriesOnBall Q hκ.le 0 1
    (by norm_num) (by norm_num) (by simpa only [norm_one, mul_one] using hreserve)
  have hmem : V ∈ Metric.eball 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr
      (div_pos S.line_pos S.gram_pos))).mpr hV
  have hraw := hr.analyticAt_of_mem hmem
  have hread := (jetKernelReadoutContinuous p (jetKernelHalfNormParameters Q) hκ CL hCL hbound).analyticAt (S.untrimmedNonlinearMap Q hκ.le 0 1 (by norm_num) (by norm_num)
      (by simpa only [norm_one, mul_one] using hreserve) V)
  have hB := (hread.comp hraw).comp_of_eq
    ((ContinuousLinearMap.fst ℂ (JetKernelFiniteInputSpace p Q) ℂ).analyticAt (V, ζ)) rfl
  have hZ := (ContinuousLinearMap.snd ℂ (JetKernelFiniteInputSpace p Q) ℂ).analyticAt (V, ζ)
  exact (jetFlowLocalNormalize_analyticAt _ ζ hζ).comp_of_eq (hB.prod hZ) rfl

/-- The joint map is precisely the canonical integration-minus-carry readout. -/
theorem JetKernelTreeShellControl.jointBetaReadoutMap_eq
    (V : JetKernelFiniteInputSpace p Q) (ζ : ℂ)
    (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound (V, ζ) =
      jetFlowLocalEncode
        (((((jetKernelCanonicalIntegration (fun _ => g)).integration 0 V.val).normalize ζ).add
          ((V.val.normalize ζ).smul (-1))).localReadout (Q.s / 2)) := by
  unfold JetKernelTreeShellControl.jointBetaReadoutMap
  rw [S.betaReadoutMap_eq Q hκ 0 1 (by norm_num) (by norm_num)
    (by simpa only [norm_one, mul_one] using hreserve) CL hCL hbound V hsmall]
  have hone (K : JetKernel p) : K.normalize 1 = K := by
    apply JetKernel.ext_value; funext n a x; simp [JetKernel.normalize]
  rw [hone, hone, ← JetKernel.localReadout_normalize]
  congr 2
  apply JetKernel.ext_value
  funext n a x
  change _ * (_ + _) = _ * ((_ + _) + _) + (-1 : ℂ) * (_ * _)
  ring

/-- Joint local and normalization directions for the actual beta readout. -/
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryBeta (ζ : ℂ)
    (x : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ) : JetFlowLocalVector :=
  S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound
    (jetKernelFlowInputChart p Q x.1, ζ + x.2)

/-- The beta map has the requested joint derivative in all history blocks. -/
theorem JetKernelTreeShellControl.jointHistoryBeta_analyticAt
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ζ + η ≠ 0)
    (hV : ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹) :
    AnalyticAt ℂ (S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ) ((I, l), η) := by
  have hN := S.jointBetaReadoutMap_analyticAt Q hκ hreserve CL hCL hbound
    (jetKernelFlowInputChart p Q (I, l)) (ζ + η) hζ hV
  have hfst := (ContinuousLinearMap.fst ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  have hη := (ContinuousLinearMap.snd ℂ
    (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) ℂ).analyticAt ((I, l), η)
  have hin := ((jetKernelFlowInputChart p Q).analyticAt (I, l)).comp_of_eq hfst rfl
  exact hN.comp_of_eq (hin.prod (analyticAt_const.add hη)) rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetFlowLocalNormalize`

```lean
@[expose] noncomputable def jetFlowLocalNormalize (ζ : ℂ) (l: JetFlowLocalVector):
 JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.localReadout_normalize`

```lean
theorem JetKernel.localReadout_normalize {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (ζ : ℂ) (s: ℝ):
 jetFlowLocalEncode ((K.normalize ζ).localReadout s) =
 jetFlowLocalNormalize ζ (jetFlowLocalEncode (K.localReadout s))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetFlowLocalNormalize_analyticAt`

```lean
theorem jetFlowLocalNormalize_analyticAt (l: JetFlowLocalVector) (ζ : ℂ) (hζ : ζ ≠ 0):
 AnalyticAt ℂ (fun x: JetFlowLocalVector × ℂ => jetFlowLocalNormalize x.2 x.1) (l, ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointBetaReadoutMap`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.jointBetaReadoutMap
 (x: JetKernelFiniteInputSpace p Q × ℂ): JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointBetaReadoutMap_analyticAt`

```lean
theorem JetKernelTreeShellControl.jointBetaReadoutMap_analyticAt
 (V: JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
 (hV: ‖V‖ < (c₁ / cΓ)⁻¹):
 AnalyticAt ℂ (S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound) (V, ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointBetaReadoutMap_eq`

```lean
theorem JetKernelTreeShellControl.jointBetaReadoutMap_eq
 (V: JetKernelFiniteInputSpace p Q) (ζ : ℂ)
 (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 S.jointBetaReadoutMap Q hκ hreserve CL hCL hbound (V, ζ) =
 jetFlowLocalEncode
 (((((jetKernelCanonicalIntegration (fun _ => g)).integration 0 V.val).normalize ζ).add
 ((V.val.normalize ζ).smul (-1))).localReadout (Q.s / 2))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryBeta`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.jointHistoryBeta (ζ : ℂ)
 (x: (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ): JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointHistoryBeta_analyticAt`

```lean
theorem JetKernelTreeShellControl.jointHistoryBeta_analyticAt
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ζ + η ≠ 0)
 (hV: ‖jetKernelFlowInputChart p Q (I, l)‖ < (c₁ / cΓ)⁻¹):
 AnalyticAt ℂ (S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ) ((I, l), η)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
