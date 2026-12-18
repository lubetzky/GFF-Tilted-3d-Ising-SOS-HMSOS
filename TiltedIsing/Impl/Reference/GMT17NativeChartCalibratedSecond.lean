-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartTwoStartReadout
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory
import TiltedIsing.Impl.Reference.GMT17NativeChartRestartReadout
import Mathlib.Tactic

/-! # The calibrated restart at the second shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The full folded kinetic subtraction minus the calibrated centered
subtraction in incoming normalized fields. -/
noncomputable def chartCalibratedInputDefect (D : InfraredShellData) (z : ℂ) :
    JetKernel chartCellFermi :=
  (((chartFoldedKinetic z).smul 2).add
    (((chartTwoStartUnitCandidate D).kin 1 z).smul (-1))).normalize (1 + z)

/-- On the same predecessor and incoming ratio, the calibrated
prepared input is the two-start preparation plus the signed defect. -/
theorem chartCalibratedInput_eq_twoStarts_add_defect (D : InfraredShellData)
    (h : Hist 1) (V : JetKernel chartCellFermi) :
    ((chartTwoStartUnitCandidate D).input h V) =
      (chartSecondTwoStartInput h V).add (chartCalibratedInputDefect D (KernelChart.z h)) := by
  apply JetKernel.ext_value
  funext n l x
  simp only [KernelChart.input, one_ne_zero, ite_false, chartSecondTwoStartInput,
    chartCalibratedInputDefect, JetKernel.add, JetKernel.normalize, JetKernel.smul]
  have hq :
      (jetLocalQuartic (chartTwoStartUnitCandidate D).p (h (Fin.last 1)).1.2.2).value n l x =
        (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2).value n l x := rfl
  rw [hq]
  ring

private theorem secondRestart_input_eq (C : KernelChart) (h : Hist 1) (B : JetKernel C.p) :
    let c := (h (Fin.last 1)).1
    C.input h (C.next (j := 0) h B) =
      (((C.embed 1 ⟨c.1, c.2.1, 0⟩).add (C.rem 1 B)).normalize (1 + KernelChart.z h)).add
        (jetLocalQuartic C.p c.2.2) := by
  intro c
  apply JetKernel.ext_value
  funext n l x
  simp only [KernelChart.input, KernelChart.next, KernelChart.oldLocal, one_ne_zero, ite_false,
    JetKernel.add, JetKernel.normalize, JetKernel.smul, Nat.zero_add, c]
  ring

private theorem chartCalibratedRestart_input_eq_cell (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) :
    let C := chartTwoStartUnitCandidate D
    let A := chartCellCandidate D
    C.input h (C.next (j := 0) h B) = A.input h (A.next (j := 0) h B) := by
  intro C A
  exact (secondRestart_input_eq C h B).trans (secondRestart_input_eq A h B).symm

/-- In the causal restart the centered kinetic term added by `next`
cancels the one subtracted by `input`. The mass and residual velocity
remain in the normalized input, along with the cell-sampled remainder
and the reinsertion with the prescribed normalized quartic. -/
theorem chartCalibratedRestart_input (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) :
    let C := chartTwoStartUnitCandidate D
    let c := (h (Fin.last 1)).1
    C.input h (C.next (j := 0) h B) =
      (((C.embed 1 ⟨c.1, c.2.1, 0⟩).add (C.rem 1 B)).normalize (1 + KernelChart.z h)).add
        (jetLocalQuartic chartCellFermi c.2.2) :=
  secondRestart_input_eq (chartTwoStartUnitCandidate D) h B

/-- The chart contracts the actual trimmed predecessor, including its
residual local coefficients and the normalized reinsertion. -/
theorem chartCalibratedRestart_step (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) :
    let C := chartTwoStartUnitCandidate D
    let c := (h (Fin.last 1)).1
    C.step h (C.next (j := 0) h B) =
      (jetKernelCanonicalIntegration (fun _ => C.pair h)).integration 1
        ((((C.embed 1 ⟨c.1, c.2.1, 0⟩).add (C.rem 1 B)).normalize
          (1 + KernelChart.z h)).add (jetLocalQuartic chartCellFermi c.2.2)) := by
  intro C c
  exact congrArg ((jetKernelCanonicalIntegration (fun _ => C.pair h)).integration 1)
    (chartCalibratedRestart_input D h B)

/-- With a prescribed common history, calibrating the kinetic unit
does not change the raw kernel in the restarted step. The canceled
kinetic term depends on the unit. The line, trim, and residual local
coefficients of the input are shared at these prescribed coordinates. -/
theorem chartCalibratedRestart_step_eq_cell (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) :
    let C := chartTwoStartUnitCandidate D
    let A := chartCellCandidate D
    C.step h (C.next (j := 0) h B) = A.step h (A.next (j := 0) h B) := by
  intro C A
  exact congrArg ((jetKernelCanonicalIntegration (fun _ => A.pair h)).integration 1)
    (chartCalibratedRestart_input_eq_cell D h B)

/-- The calibrated chart's two scalar outputs from its signed unary
and branching terms at zero prescribed mass and residual velocity.
The factor `2U` is used in the ratio and in the resulting divisor. -/
theorem chartCalibratedRestart_readouts_of_zero_mass_slope_of_finiteAt
    (D : InfraredShellData) (h : Hist 1) (B : JetKernel chartCellFermi)
    (hν : (h (Fin.last 1)).1.1 = 0) (hv : (h (Fin.last 1)).1.2.1 = 0)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    let C := chartTwoStartUnitCandidate D
    let G := jetKernelCanonicalIntegration (fun _ => C.pair h)
    let t := infraredScale D 2
    let I := (C.rem 1 B).normalize (1 + KernelChart.z h)
    let P := C.input h (C.next (j := 0) h B)
    let S := G.selfPart 1 I
    let N := G.branchingPart 1 P
    let u := (h (Fin.last 1)).1.2.2
    let r := C.read h (C.step h (C.next (j := 0) h B))
    I.FiniteAt κ b t → (G.selfPart 1 P).FiniteAt κ b t →
      S.FiniteAt κ b t → N.FiniteAt κ b t →
      let z := ((S.localReadout t).slope 0 0 + (N.localReadout t).slope 0 0) /
        (2 * chartCellUnit 0 0)
      let l := (S.localReadout t).quartic + (N.localReadout t).quartic
      r.2.1 = z ∧ r.1.quartic = u + l ∧
        r.2.2 / 2 = quarticIncrement (u + l) z u / 2 := by
  intro C G t I P S N u r hI hSP hS hN z l
  let A := chartCellCandidate D
  let P' := A.input h (A.next (j := 0) h B)
  have hP : P = P' := chartCalibratedRestart_input_eq_cell D h B
  let N' := G.branchingPart 1 P'
  have hSP' : (G.selfPart 1 P').FiniteAt κ b t := by rw [← hP]; exact hSP
  have hN' : N'.FiniteAt κ b t := by dsimp only [N']; rw [← hP]; exact hN
  obtain ⟨hz, hl, _⟩ := chartRestart_readouts_of_zero_mass_slope_of_finiteAt D h B hν hv hκ hb
    hI hSP' hS hN'
  let V : JetKernel chartCellFermi := C.step h (C.next (j := 0) h B)
  let V' : JetKernel chartCellFermi := A.step h (A.next (j := 0) h B)
  have hV : V = V' := chartCalibratedRestart_step_eq_cell D h B
  have hN_eq : N = N' := congrArg (G.branchingPart 1) hP
  change (V'.localReadout t).quartic = u + ((S.localReadout t).quartic + (N'.localReadout t).quartic) at hl
  change (A.read h V').2.1 =
    ((S.localReadout t).slope 0 0 + (N'.localReadout t).slope 0 0) / chartCellUnit 0 0 at hz
  have hq : r.1.quartic = u + l := by
    change (V.localReadout t).quartic = u + l
    rw [hV, hl]
    dsimp only [l]
    rw [hN_eq]
  have hr : r.2.1 = z := by
    change (C.read h V).2.1 = z
    have he : (C.read h V).2.1 = (A.read h V).2.1 / 2 := chartTwoStartUnit_read_ratio D h V
    rw [he, hV, hz, div_div, mul_comm (chartCellUnit 0 0)]
    dsimp only [z]
    rw [hN_eq]
  refine ⟨hr, hq, ?_⟩
  change quarticIncrement r.1.quartic r.2.1 u / 2 = _
  rw [hq, hr]

/-- The actual step measures the full horizontal slope in units
`2U`. With an independently computed Taylor reference scalar, the
physical quartic readout uses that scalar in the outgoing divisor.
The displayed equality measures precisely the normalization change. -/
theorem chartCalibratedRestart_read_quartic_sub_reference (D : InfraredShellData)
    (h : Hist 1) (B : JetKernel chartCellFermi) (ρ : ℂ) :
    let C := chartTwoStartUnitCandidate D
    let R := C.read h (C.step h (C.next (j := 0) h B))
    let u := (h (Fin.last 1)).1.2.2
    R.2.2 / 2 - quarticIncrement R.1.quartic ρ u / 2 =
      R.1.quartic / 2 * (((1 + R.2.1) ^ 2)⁻¹ - ((1 + ρ) ^ 2)⁻¹) := by
  intro C R u
  have h : R.2.2 = quarticIncrement R.1.quartic R.2.1 u := rfl
  rw [h]
  simp only [quarticIncrement, div_eq_mul_inv]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
