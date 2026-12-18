-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
public import TiltedIsing.Impl.RG.JetKernelTreeFullChart
import Mathlib.Tactic

/-! # The beta readout as a continuous linear map

This is the actual symbol-jet readout on the complete untrimmed kernel
chart. -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Addition of finite-norm kernels is respected by all seven readouts. -/
theorem jetPropagatorMark_readout_add
    {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) (κ ρ s s' : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s) :
    jetFlowLocalEncode ((K.add L).localReadout s') =
      jetFlowLocalEncode (K.localReadout s') + jetFlowLocalEncode (L.localReadout s') := by
  have hh := jetPropagatorMark_readout_finSum ![K,L] (fun _ => 1) κ ρ s s' hκ hρ hs
    (by intro j; fin_cases j <;> assumption)
  have he : JetKernel.finSum (fun j : Fin 2 => (![K,L] j).smul 1) = K.add L := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.finSum, JetKernel.smul, JetKernel.add, Fin.sum_univ_two]
  rw [he] at hh
  simpa [Fin.sum_univ_two] using hh

/-- Complex scalar multiplication commutes with the genuine readout. -/
theorem jetPropagatorMark_readout_smul
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (z : ℂ) (κ ρ s s' : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    jetFlowLocalEncode ((K.smul z).localReadout s') = z • jetFlowLocalEncode (K.localReadout s') := by
  have hh := jetPropagatorMark_readout_finSum (fun _ : Unit => K) (fun _ => z) κ ρ s s' hκ hρ hs
    (fun _ => hK)
  have he : JetKernel.finSum (fun _ : Unit => K.smul z) = K.smul z := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.finSum]
  rw [he] at hh
  simpa using hh

/-- The continuous linear readout on the full Banach
carrier, before any tree or selected-datum sum is taken. -/
theorem jetPropagatorMark_readout_clm
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ) :
    ∃ (CL : ℝ) (L : JetKernelTreeFullSpace p Q →L[ℂ] JetFlowLocalVector),
      0 < CL ∧ (∀ K, L K = jetFlowLocalEncode (K.val.localReadout Q.s)) ∧
      (∀ K, ‖L K‖ ≤ CL * Q.ρ⁻¹ ^ 2 * ‖K‖) := by
  let A : JetKernelTreeFullSpace p Q →ₗ[ℂ] JetFlowLocalVector := {
    toFun := fun K => jetFlowLocalEncode (K.val.localReadout Q.s)
    map_add' K M := jetPropagatorMark_readout_add K.val M.val Q.κ Q.ρ Q.s Q.s
      hκ Q.rho_pos Q.scale_pos K.property M.property
    map_smul' z K := jetPropagatorMark_readout_smul K.val z Q.κ Q.ρ Q.s Q.s
      hκ Q.rho_pos Q.scale_pos K.property }
  obtain ⟨CL, hCL, hb⟩ := jetLocalReadout_norm_bound Q.κ hκ
  have hn (K : JetKernelTreeFullSpace p Q) : ‖A K‖ ≤ CL * Q.ρ⁻¹ ^ 2 * ‖K‖ := by
    have hh := (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le
      (K.val.localReadout Q.s))).trans (hb p K.val Q.ρ Q.s hρ Q.scale_pos K.property)
    have ht : ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.val.normAt Q.κ Q.ρ Q.s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.property.ne
    have hr := ENNReal.toReal_mono ht hh
    change ‖jetFlowLocalEncode (K.val.localReadout Q.s)‖ ≤
      CL * Q.ρ⁻¹ ^ 2 * (K.val.normAt Q.κ Q.ρ Q.s).toReal
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ CL * Q.ρ⁻¹ ^ 2)] using hr
  exact ⟨CL, A.mkContinuous (CL * Q.ρ⁻¹ ^ 2) hn, hCL, (fun _ => rfl), hn⟩

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_readout_add`

```lean
theorem jetPropagatorMark_readout_add
 {p: Fin 2 → ℝ × ℝ} (K L: JetKernel p) (κ ρ s s' : ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hK: K.FiniteAt κ ρ s) (hL: L.FiniteAt κ ρ s):
 jetFlowLocalEncode ((K.add L).localReadout s') =
 jetFlowLocalEncode (K.localReadout s') + jetFlowLocalEncode (L.localReadout s')
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_readout_smul`

```lean
theorem jetPropagatorMark_readout_smul
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (z: ℂ) (κ ρ s s' : ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s) (hK: K.FiniteAt κ ρ s):
 jetFlowLocalEncode ((K.smul z).localReadout s') = z • jetFlowLocalEncode (K.localReadout s')
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_readout_clm`

```lean
theorem jetPropagatorMark_readout_clm
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ):
 ∃ (CL: ℝ) (L: JetKernelTreeFullSpace p Q →L[ℂ] JetFlowLocalVector),
 0 < CL ∧ (∀ K, L K = jetFlowLocalEncode (K.val.localReadout Q.s)) ∧
 (∀ K, ‖L K‖ ≤ CL * Q.ρ⁻¹ ^ 2 * ‖K‖)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
