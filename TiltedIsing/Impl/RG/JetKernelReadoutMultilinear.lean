-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelReadoutChart
public import TiltedIsing.Impl.RG.JetKernelConcreteDatum
import Mathlib.Tactic

/-! # Untrimmed multilinear coefficients for beta functions
 An actual normalized datum
is lifted into the full next-scale chart before applying the continuous
source readout. No local information is recovered from a trimmed kernel.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Lift a pretrim-bounded multilinear kernel into the full next-scale chart. -/
@[expose] noncomputable def jetKernelUntrimmedMultilinear_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A : ℝ) (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖) :
    MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) where
  toFun v := ⟨M v, JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ Q.scale_pos.le
    ((hM v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))))⟩
  map_update_add' v i X Y := Subtype.ext (M.map_update_add v i X Y)
  map_update_smul' v i c X := Subtype.ext (M.map_update_smul v i c X)

/-- The untrimmed lift loses no constant in the scale comparison. -/
theorem jetKernelUntrimmedMultilinear_norm_le_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A : ℝ) (hA : 0 ≤ A) (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (v : Fin r → JetKernelFiniteInputSpace p Q) :
    ‖jetKernelUntrimmedMultilinear_of_pretrimBound Q hκ M A hM v‖ ≤ A * ∏ i, ‖v i‖ := by
  have hb := ((M v).normAt_half_le_pretrimNorm Q.κ Q.ρ Q.s hκ Q.scale_pos.le).trans (hM v)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
    ← ENNReal.ofReal_mul hA] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The actual untrimmed operator is continuous in all of its input slots. -/
@[expose] noncomputable def jetKernelUntrimmedContinuous_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A : ℝ) (hA : 0 ≤ A) (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖) :
    ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) :=
  (jetKernelUntrimmedMultilinear_of_pretrimBound Q hκ M A hM).mkContinuous A
    (jetKernelUntrimmedMultilinear_norm_le_of_pretrimBound Q hκ M A hA hM)

/-- Readout of an actual untrimmed datum as a continuous multilinear operator. -/
@[expose] noncomputable def jetKernelReadoutContinuous_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A : ℝ) (hA : 0 ≤ A) (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (CL : ℝ) (hCL : 0 ≤ CL)
    (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
      ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
      JetFlowLocalVector :=
  (jetKernelReadoutContinuous p (jetKernelHalfNormParameters Q) hκ CL hCL hbound).compContinuousMultilinearMap (jetKernelUntrimmedContinuous_of_pretrimBound Q hκ.le M A hA hM)

/-- Signed identification of the datum readout with the source symbol jets. -/
theorem jetKernelReadoutContinuous_of_pretrimBound_apply
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A : ℝ) (hA : 0 ≤ A) (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (CL : ℝ) (hCL : 0 ≤ CL)
    (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
      ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))
    (v : Fin r → JetKernelFiniteInputSpace p Q) :
    jetKernelReadoutContinuous_of_pretrimBound Q hκ M A hA hM CL hCL hbound v =
      jetFlowLocalEncode ((M v).localReadout (Q.s / 2)) := rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetKernelUntrimmedMultilinear_of_pretrimBound`

```lean
@[expose] noncomputable def jetKernelUntrimmedMultilinear_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A: ℝ) (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖):
 MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelUntrimmedMultilinear_norm_le_of_pretrimBound`

```lean
theorem jetKernelUntrimmedMultilinear_norm_le_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A: ℝ) (hA: 0 ≤ A) (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (v: Fin r → JetKernelFiniteInputSpace p Q):
 ‖jetKernelUntrimmedMultilinear_of_pretrimBound Q hκ M A hM v‖ ≤ A * ∏ i, ‖v i‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelUntrimmedContinuous_of_pretrimBound`

```lean
@[expose] noncomputable def jetKernelUntrimmedContinuous_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A: ℝ) (hA: 0 ≤ A) (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖):
 ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReadoutContinuous_of_pretrimBound`

```lean
@[expose] noncomputable def jetKernelReadoutContinuous_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A: ℝ) (hA: 0 ≤ A) (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (CL: ℝ) (hCL: 0 ≤ CL)
 (hbound: ∀ K: JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
 ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude: ℝ) ≤
 ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2)):
 ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
 JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReadoutContinuous_of_pretrimBound_apply`

```lean
theorem jetKernelReadoutContinuous_of_pretrimBound_apply
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A: ℝ) (hA: 0 ≤ A) (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (CL: ℝ) (hCL: 0 ≤ CL)
 (hbound: ∀ K: JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
 ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude: ℝ) ≤
 ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))
 (v: Fin r → JetKernelFiniteInputSpace p Q):
 jetKernelReadoutContinuous_of_pretrimBound Q hκ M A hA hM CL hCL hbound v =
 jetFlowLocalEncode ((M v).localReadout (Q.s / 2))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
