-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBetaReadoutDerivative
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-! # Signed action differential through the literal localized beta -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- On either chart, an action differential in the full kernel norm
transports to the localized quartic beta under `D.read`. Its readout-dependent
part is a signed sum of the same action marks. The prescribed incoming
quartic contributes its own differential.

This is the full-slope convention. A residual physical slope parallel to
`D.unitJet` changes the full-slope divisor relative to the divisor.
For physical readouts and derivatives, use `betaAtReferenceRatio` and
`item4_prescribed_hasFDerivAt`. -/
theorem KernelChart.read_beta_hasFDerivAt_of_actionDerivative
    (D : KernelChart) {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type}
    (κ b : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b) (H : E → Hist j) (x : E) :
    let s := infraredScale D.shell (j + 1)
    let Q : JetKernelTreeNormParameters :=
      ⟨κ, b, s, zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
    ∀ (B : E → JetKernelTreeFullSpace D.p Q) (dB : E →L[ℂ] JetKernelTreeFullSpace D.p Q)
      (M : I → E → JetKernelTreeFullSpace D.p Q) (dq : E →L[ℂ] ℂ),
      HasFDerivAt B dB x → (∀ v, HasSum (fun a => M a v) (dB v)) →
      HasFDerivAt (fun y => (H y (Fin.last j)).1.2.2) dq x →
      let l := ((B x).val.localReadout s).quartic
      let z := ((B x).val.localReadout s).slope 0 0 / D.unitJet 0 0
      1 + z ≠ 0 →
      ∃ dβ : E →L[ℂ] ℂ,
        HasFDerivAt (fun y => (D.read (H y) (B y).val).2.2) dβ x ∧
        ∀ v : E, HasSum (fun a =>
          ((1 + z) ^ 2)⁻¹ * (((M a v).val.localReadout s).quartic) -
          ((2 * l) / (1 + z) ^ 3) * (((M a v).val.localReadout s).slope 0 0 / D.unitJet 0 0))
          (dβ v + dq v) := by
  intro s Q B dB M dq hB hM hq l z hn
  obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hκ hb
  let P : JetFlowLocalVector →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin 2 → Fin 2 → ℂ) ℂ).comp (ContinuousLinearMap.snd ℂ _ _)
  let Slope : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (φ := fun _ : Fin 2 => ℂ) 0).comp
      ((ContinuousLinearMap.proj (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0).comp P)
  let G : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let L := G.comp F
  let Z := (D.unitJet 0 0)⁻¹ • (Slope.comp F)
  have hL (V : JetKernelTreeFullSpace D.p Q) : L V = (V.val.localReadout s).quartic := by
    change G (F V) = _
    rw [hF]
    rfl
  have hZ (V : JetKernelTreeFullSpace D.p Q) : Z V = (V.val.localReadout s).slope 0 0 / D.unitJet 0 0 := by
    change (D.unitJet 0 0)⁻¹ * Slope (F V) = _
    rw [hF]
    change (D.unitJet 0 0)⁻¹ * (V.val.localReadout s).slope 0 0 = _
    rw [div_eq_mul_inv, mul_comm]
  let dl := L.comp dB
  let dz := Z.comp dB
  have hl : HasFDerivAt (fun y => ((B y).val.localReadout s).quartic) dl x := by
    simpa only [Function.comp_def, hL, dl] using L.hasFDerivAt.comp x hB
  have hz : HasFDerivAt (fun y => ((B y).val.localReadout s).slope 0 0 / D.unitJet 0 0) dz x := by
    simpa only [Function.comp_def, hZ, dz] using Z.hasFDerivAt.comp x hB
  refine ⟨((1 + z) ^ 2)⁻¹ • dl - ((2 * l) / (1 + z) ^ 3) • dz - dq,
    D.read_beta_hasFDerivAt_of_coordinates H (fun y => (B y).val) x dl dz dq hl hz hq hn, ?_⟩
  intro v
  have hsl := (L.hasSum (hM v)).mul_left (((1 + z) ^ 2)⁻¹)
  have hsz := (Z.hasSum (hM v)).mul_left ((2 * l) / (1 + z) ^ 3)
  have hsum := hsl.sub hsz
  have hEq : (((1 + z) ^ 2)⁻¹ • dl - ((2 * l) / (1 + z) ^ 3) • dz - dq) v + dq v =
      ((1 + z) ^ 2)⁻¹ * L (dB v) - ((2 * l) / (1 + z) ^ 3) * Z (dB v) := by
    change _ - dq v + dq v = _
    rw [sub_add_cancel]
    rfl
  rw [hEq]
  simpa only [hL, hZ] using hsum

end TiltedIsing.Impl.RG.Packet3
