-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDilation
public import TiltedIsing.Impl.Reference.PlaneShellDilationMoments
public import TiltedIsing.Impl.Reference.PlaneTerminalContactDilation
import Mathlib.Tactic

/-! # Adjacent signed plane shells in the same position units -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem tupleSector_sum (m : Fin 2) (r : ℕ) :
    ∑ k : Fin (r+1), (nativePositionTupleSector m k).val = m.val := by
  rw [Fin.sum_univ_succ]
  simp [nativePositionTupleSector]

/-- Transport the entire signed shell at equal prescribed histories.
Local rows are transported along with the carry and contracted rows. -/
theorem selectedPositionPlaneShellAtRatio_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^(j+1))⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/4 →
      ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C)
        (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
        (incoming outgoing : ℂ),
        (∀ m l q, (labels.directions m l q).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let G := nativePositionShellGeometryPAtRatio D j z
        let G' := nativePositionShellGeometryPAtRatio D (j+1) z
        nativePositionPlaneWords_half (nativePositionShellWordLabels labels contacts)
            (nativePositionShellCoefficients labels contacts G' nativePositionTrimGeometryP
              incoming outgoing U localRows) =
          nativePositionShellCoefficients labels contacts G nativePositionTrimGeometryP
            incoming outgoing (nativePositionPlaneWords_half labels U)
            (nativePositionPlaneWords_half contacts localRows) := by
  obtain ⟨κ₀, hκ₀, hSubset⟩ := selectedPositionPlaneTrimmedSubsetAtRatio_half_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g z j D R hg hg' hz κ hκ hcap I C labels contacts U localRows incoming outgoing
    hDirs hMass G G'
  have hR : 0 < R := by dsimp [R]; positivity
  funext m l
  cases l with
  | carry l br =>
      exact nativePositionShellCoefficients_carry_half_of_weighted labels contacts G G'
        incoming outgoing U (nativePositionPlaneWords_half contacts localRows) localRows
        l br κ R hκ hR (hMass m l)
  | wick r p K contracted br =>
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
      let ζ (m : Fin 2) := if m = 0 then outgoing else (1 : ℂ)
      let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
      exact (hSubset i g z j hg hg' hz κ hκ hcap K 0
        (fun k => labels.directions _ (p k)) (fun k => hDirs _ (p k))
        (fun k => ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩) nativePositionTupleSource
        (tupleSector_sum m r) (nativePositionSourceDegree_le m) (fun k => U _ (p k))
        (fun k => d (nativePositionTupleSector m k)) factor (ζ m)
        (fun k => hMass _ (p k))).2 br
  | contact l => rfl

/-- The signed terminal contact also aligns at equal histories, for
both its proper unary contributions and its positive-order
contributions. -/
theorem selectedPositionPlaneMarkedContactAtRatio_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^(j+1))⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/4 →
      ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (incoming : ℂ) (l : NativePositionLocalLabel 1),
        (∀ m l q, (labels.directions m l q).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        nativePositionPlaneMarkedTaylorContactWith labels
            (nativePositionShellGeometryPAtRatio D j z) incoming
            (nativePositionPlaneWords_half labels U) l =
          nativePositionPlaneMarkedTaylorContactWith labels
            (nativePositionShellGeometryPAtRatio D (j+1) z) incoming U l := by
  obtain ⟨κ₀, hκ₀, hSubset⟩ := selectedPositionPlaneTrimmedSubsetAtRatio_half_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g z j D R hg hg' hz κ hκ hcap I labels U incoming l hDirs hMass
  refine nativePositionPlaneMarkedTaylorContactWith_half_of_coefficient_half labels _ _
    incoming U l ?_ ?_
  · intro k K dirs raw
    exact (hSubset i g z j hg hg' hz κ hκ hcap K.val 0 dirs
      (fun _ => hDirs 1 k) (fun _ => ⟨.inl ⟨0, labels.positive 1 k⟩⟩)
      (fun q => ⟨0,q⟩) (by simp) (by decide)
      (fun _ => U 1 k) (fun _ => incoming⁻¹) 1 1 (fun _ => hMass 1 k)).1
  · intro r p K dirs raw
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
    exact (hSubset i g z j hg hg' hz κ hκ hcap K.val 0 dirs
      (fun k => hDirs _ (p k)) (fun k => ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩)
      nativePositionTupleSource (tupleSector_sum 1 r) (by decide)
      (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1 1
      (fun k => hMass _ (p k))).1

end TiltedIsing.Impl.Reference.Packet7R1
