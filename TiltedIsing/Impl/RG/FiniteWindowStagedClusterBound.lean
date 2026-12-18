-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseAssemble
public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumCap
import TiltedIsing.Impl.RG.FiniteWindowStagedClusterEnvelope
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # The staged cluster bound on the selected chart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters TiltedIsing.Impl.Grassmann

/-- The selected ordinary cap gives the staged cluster bound given the
finite Gaussian envelope on each perturbation disc. -/
theorem packet9StagedClusterBound_of_fieldWeightFloor_and_envelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hFieldWeightFloor : Packet9StagedVacuumFieldWeightFloor P)
    (hEnvelope : ∀ {m : ℕ} (C : Fin m → ℂ) (X Y : Alg m),
      scalarPart X = 0 → scalarPart Y = 0 →
      (∀ a : ℂ, parityMap _ (splitAlg (X + a • Y)) = splitAlg (X + a • Y)) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ U : Finset (Fin (4 * m)), ∃ u : ℕ → ℝ, Summable u ∧
        ∀ (n : ℕ) (a : ℂ), ‖a‖ < ρ →
          ‖(basis m).coord U (stepLogCoefficient C (X + a • Y) n)‖ ≤ u n) :
    Packet9StagedClusterBound P := by
  obtain ⟨t₁, ht₁, hCap⟩ := stagedVacuumLog_summable_of_ordinaryCap_of_fieldWeightFloor P
    hFieldWeightFloor
  refine ⟨t₁, ht₁, ?_⟩
  intro i g j L hL N m F H κ t w hz _ hSide hH hκ _ ht _ hMass hBase T hT y hy
  let a₀ := packet9PreparedShellCoordinates w g F j 0
  let X := substitute (packet9ShellOfCoordinates a₀)
  let Y := substitute (packet9ShellOfCoordinates (stagedLowModeProjection w y))
  have hVac := hCap i g j L hL N hz hSide κ H hκ hH a₀
    (hMass.trans (ENNReal.ofReal_le_ofReal ht))
  have hX : scalarPart X = 0 := by
    dsimp only [X]
    rw [scalarPart_substitute]
    exact (stagedShell_coord w a₀ ∅).trans hBase
  have hY : scalarPart Y = 0 := by
    dsimp only [Y]
    rw [scalarPart_substitute]
    refine (stagedShell_coord w _ ∅).trans ?_
    rw [stagedLowModeProjection_apply, ite_eq_right (fun h => Finset.not_nonempty_empty h.1)]
  have hRep (a : ℂ) : substitute (packet9ShellOfCoordinates (a₀ + a • stagedLowModeProjection w y)) =
      X + a • Y := by
    change substitute (stagedShellLin w (a₀ + a • stagedLowModeProjection w y)) = _
    rw [map_add, map_smul, map_add, map_smul]
    rfl
  have hEven (a : ℂ) : parityMap _ (splitAlg (X + a • Y)) = splitAlg (X + a • Y) := by
    rw [← hRep a]
    have he : Packet9ReferenceEven (packet9ShellOfCoordinates (a₀ + a • stagedLowModeProjection w y)) := by
      apply stagedShell_even_of_odd_coord_zero
      intro S hS
      rw [stagedShell_coord, Pi.add_apply, Pi.smul_apply, stagedLowModeProjection_apply,
        ite_eq_right (fun h => hS h.2.2), smul_zero, add_zero]
      exact packet9PreparedShellCoordinates_odd w g F j 0 S hS
    unfold Packet9ReferenceEven at he
    unfold splitAlg substitute
    rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_exteriorMap, he]
  obtain ⟨ρ, hρ, hbound⟩ := hEnvelope (stagedStepCov w g j) X Y hX hY hEven hVac
  refine ⟨ρ, hρ, fun U => ?_⟩
  obtain ⟨u, hu, hU⟩ := hbound U
  refine ⟨u, hu, fun n a ha => ?_⟩
  rw [stagedCumulantTest_diag, hRep a]
  exact hU n a ha

/-- The staged cluster bound on the selected member, at the field-weight
floor supplied by the labelled vacuum estimate. -/
theorem packet9StagedClusterBound_of_fieldWeightFloor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hFieldWeightFloor : Packet9StagedVacuumFieldWeightFloor P) :
    Packet9StagedClusterBound P :=
  packet9StagedClusterBound_of_fieldWeightFloor_and_envelope P hFieldWeightFloor
    stagedStepLog_summableBound_of_vacuumLog

/-- The ordinary cap gives the staged cluster bound on every selected member. -/
theorem packet9StagedClusterBound_holds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    Packet9StagedClusterBound P :=
  packet9StagedClusterBound_of_fieldWeightFloor P (packet9StagedVacuumFieldWeightFloor_holds P)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
