-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshError
public import TiltedIsing.Impl.Reference.PositionUndividedQuartic
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import Mathlib.Tactic

/-! # The diagonal mesh of the uncontracted ordinary vertex -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- Reanchoring the uncontracted ordinary vertex leaves its diagonal
quadratic mesh unchanged. -/
theorem selectedPositionUncontractedQuadraticRead_eq_carry
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k})
    (w : ℤˣ) (axis : Option (Fin 2)) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    let dirs := fun l => labels.directions _ (p l)
    K.pairs = 0 →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, w) ∈ lowShellModes c L j) →
    nativePositionQuadraticMeshRead c L w axis (nativeSuccessorPairedJetWord c L T a
        K.colors (K.directions dirs) (nativePositionUndividedTupleRow labels D g j L U p k)) =
      nativePositionQuadraticMeshRead c L w axis (nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 (p 0)) (labels.directions 0 (p 0)) (U 0 (p 0))) := by
  intro D c T a K dirs hPairs hMode
  let keep : Fin 0 → Σ l : Fin (0+1), Fin (nativePositionTupleSector 0 l).val := Fin.elim0
  let row := nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs)
    (nativePositionUndividedTupleRow labels D g j L U p k)
  let incoming := nativeSuccessorPairedJetWord c L T a (labels.colors 0 (p 0))
    (labels.directions 0 (p 0)) (U 0 (p 0))
  have h := nativePositionQuadraticMeshRead_of_maskedPairCoords c L T j w axis hMode
    (Finset.univ : Finset Unit) (fun _ => row) incoming 1 (fun u _ hNeutral _ => by
      have H := selectedPositionTorusFullSubset_coord_eq_input P i g j hz hL
        (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l)) dirs
        (fun l x => hDirs _ _ x) keep (fun l => U _ (p l)) u K hPairs hNeutral
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      exact H)
  simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul] using h

/-- The order-zero quadratic term and the carried contact have the same
large-period limit whenever the engineering masses are uniformly bounded.
At finite period the error is bounded by the two row mesh errors. -/
theorem selectedPositionUncontractedQuadraticContact_error_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
    (U : NativePositionWords labels) [hUF : ∀ n l, IsFiniteMeasure (U n l).variation]
    (p : NativePositionShellTuple I 0 0)
    (k : {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
    ∀ (w : ℤˣ) (axis : Option (Fin 2)),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := packet7C3Parameters D
    let lab : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1,i))
    let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
      else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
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
      G K.colors 1 row lab
    let inputContact := nativePositionContactAmplitude (m := 0) (nativePositionCarryTrim labels (p 0))
      G (labels.colors 0 (p 0)) 1 input lab
    [IsFiniteMeasure row.variation] →
    rowMass < ⊤ → inputMass < ⊤ → K.pairs = 0 → Real.pi / T ≤ R/2/2 →
    Real.pi ≤ L →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n, hn⟩, w) ∈ lowShellModes c L j) →
    ‖J * (rowContact - inputContact)‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
        (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * (rowMass + inputMass) := by
  intro w axis D c T R Q lab J hR G K dirs row input rowMass inputMass rowContact inputContact
    hFin hRow hInput hPairs hFine hPeriod hMode
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  let test := nativePositionQuadraticMeshRead c L w axis
  let y := nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) row
  let x := nativeSuccessorPairedJetWord c L T a (labels.colors 0 (p 0)) (dirs 0) input
  let C := ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*(R/2)*ρ^2))) *
    (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))
  have hRead : test y = test x :=
    selectedPositionUncontractedQuadraticRead_eq_carry P i g j hz hL labels hDirs U p k w axis hPairs hMode
  have hy : ‖test y - J * rowContact‖ₑ ≤ C * rowMass :=
    nativePositionQuadraticContact_meshError_le D hL j κ ρ R hR hκ hρ hFine hPeriod
      w axis hMode K.colors (K.directions dirs) (K.trim dirs (by decide)) row hRow
  have : IsFiniteMeasure input.variation := hUF 0 (p 0)
  have hx : ‖test x - J * inputContact‖ₑ ≤ C * inputMass :=
    nativePositionQuadraticContact_meshError_le D hL j κ ρ R hR hκ hρ hFine hPeriod w axis hMode
      (labels.colors 0 (p 0)) (dirs 0) (nativePositionCarryTrim labels (p 0)) input hInput
  rw [show J * (rowContact - inputContact) =
    (test x - J * inputContact) - (test y - J * rowContact) by rw [hRead]; ring]
  exact enorm_sub_le.trans ((add_le_add hx hy).trans_eq (by rw [add_comm, ← mul_add]))

end TiltedIsing.Impl.Reference.Packet7R1
