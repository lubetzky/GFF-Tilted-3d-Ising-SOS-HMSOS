-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticNativeError
import all TiltedIsing.Impl.Reference.PositionUndividedQuartic
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import Mathlib.Tactic

/-! # Comparing the carried quartic with the uncontracted one-vertex row -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- A one-vertex row with no Wick pairs and its incoming word have the
same quartic mesh readout. Reanchoring the row preserves the Fourier test
because the quartic coordinate is translation neutral. -/
theorem selectedPositionUncontractedQuarticRead_eq_carry
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [hUF : ∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    let dirs := fun l => labels.directions _ (p l)
    K.pairs = 0 → ((0,0) : ℤ × ℤ) ∈ irModes c L →
    packet7C3QuarticLogReadout c L (nativeSuccessorPairedJetWord c L T a
        K.colors (K.directions dirs) (nativePositionUndividedTupleRow labels D g j L U p k)) =
      packet7C3QuarticLogReadout c L (nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 (p 0)) (labels.directions 0 (p 0)) (U 0 (p 0))) := by
  intro D c T a K dirs hPairs hMode
  let u := packet7C3QuarticSupport c L (0,0) hMode
  let keep : Fin 0 → Σ l : Fin (0+1), Fin (nativePositionTupleSector 0 l).val := Fin.elim0
  have h := selectedPositionTorusFullSubset_coord_eq_input P i g j hz hL
    (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l)) dirs
    (fun l x => hDirs _ _ x) keep (fun l => U _ (p l)) u K hPairs
    (quarticSupport_neutral c L T hMode)
  rw [quarticLogReadout_coord c L hMode]
  exact congrArg (fun z : ℂ => (L : ℂ)^6 * z) h

/-- The order-zero quartic term and the carried contact have the same
large-period limit whenever the engineering masses are uniformly bounded.
At finite period the error is bounded by the two row mesh errors. -/
theorem selectedPositionUncontractedQuarticContact_error_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [hUF : ∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Δ : ℂ := (packet7C3Parameters D).sqrtDisc
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let G := nativePositionTrimGeometryT T R hR
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    let dirs := fun l => labels.directions _ (p l)
    let row := nativePositionUndividedTupleRow labels D g j L U p k
    let input := U 0 (p 0)
    let rowMass := ordinaryJetMass T κ ρ (R/2) R (K.directions dirs) row
    let inputMass := ordinaryJetMass T κ ρ (R/2) R (dirs 0) input
    let rowContact := nativePositionContactAmplitude (m := 0) (K.trim dirs (by decide))
      G K.colors 1 row (.inr nativePositionLocalQuarticColors)
    let inputContact := nativePositionContactAmplitude (m := 0) (nativePositionCarryTrim labels (p 0))
      G (labels.colors 0 (p 0)) 1 input (.inr nativePositionLocalQuarticColors)
    [IsFiniteMeasure row.variation] →
    rowMass < ⊤ → inputMass < ⊤ → K.pairs = 0 → Real.pi / T ≤ R/2 →
    ∀ (hMode : ((0,0) : ℤ × ℤ) ∈ irModes c L),
      (∀ w : ℤˣ, irEquiv c L (⟨(0,0),hMode⟩,w) ∈ lowShellModes c L j) →
    ‖Δ^2 * (rowContact - inputContact)‖ₑ ≤
      ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc^2 *
        ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) / (T*R*ρ^4))) *
        (rowMass + inputMass) := by
  intro D c T R Δ hR G K dirs row input rowMass inputMass rowContact inputContact
    hFin hRow hInput hPairs hFine hMode hLow
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let Q := packet7C3QuarticLogReadout c L
  let Pr := nativeReceivingLowModeProjection c L j
  let y := nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) row
  let x := nativeSuccessorPairedJetWord c L T a (labels.colors 0 (p 0)) (dirs 0) input
  let C := ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc^2 *
    ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi) / (T*R*ρ^4)))
  have hRead : Q (Pr y) = Q (Pr x) := by
    rw [show Q (Pr y) = Q y from
      selectedOrdinaryQuarticLogReadout_lowModeProjection c L j hMode hLow _,
      show Q (Pr x) = Q x from
        selectedOrdinaryQuarticLogReadout_lowModeProjection c L j hMode hLow _]
    exact selectedPositionUncontractedQuarticRead_eq_carry P i g j hz hL labels hDirs U p k hPairs hMode
  have hy : ‖Q (Pr y) - Δ^2 * rowContact‖ₑ ≤ C * rowMass :=
    nativePositionQuarticContact_meshError_le D hL j κ ρ R hR hκ hρ hFine hMode hLow
      K.colors (K.directions dirs) (K.trim dirs (by decide)) row hRow
  have : IsFiniteMeasure input.variation := hUF 0 (p 0)
  have hx : ‖Q (Pr x) - Δ^2 * inputContact‖ₑ ≤ C * inputMass :=
    nativePositionQuarticContact_meshError_le D hL j κ ρ R hR hκ hρ hFine hMode hLow
      (labels.colors 0 (p 0)) (dirs 0) (nativePositionCarryTrim labels (p 0)) input hInput
  rw [show Δ^2 * (rowContact - inputContact) =
    (Q (Pr x) - Δ^2 * inputContact) - (Q (Pr y) - Δ^2 * rowContact) by rw [hRead]; ring]
  exact enorm_sub_le.trans ((add_le_add hx hy).trans_eq (by rw [add_comm, ← mul_add]))

end TiltedIsing.Impl.Reference.Packet7R1
