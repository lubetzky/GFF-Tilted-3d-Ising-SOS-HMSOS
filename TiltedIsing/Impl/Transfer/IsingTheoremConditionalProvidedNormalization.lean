-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalAssembly
import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMoment

/-! # The Ising cutoff normalization from the area moment and fiber identity -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RGExternalDraft

/-- `prop:physical-interface-law#energy-moment` (the proof of Proposition 6.19 [`prop:physical-interface-law`]) at the empty contact
perturbation is `IsingUnperturbedEnergyMomentStatement` (the unperturbed area moment used in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]); the proof is the `physicalInterface_energyMoment`. -/
theorem isingUnperturbedEnergyMoment_proved : IsingUnperturbedEnergyMomentStatement :=
  physicalInterface_energyMoment emptyInterfacePerturbation

/-- The matching-fiber reindexing of the positive-budget partition (the proof of Proposition 6.19 [`prop:physical-interface-law`]) is
the `physicalInterfaceMatchingFiber_unperturbedBudgetIdentity`. -/
theorem isingUnperturbedMatchingFiberBudgetIdentity_proved :
    IsingUnperturbedMatchingFiberBudgetIdentity :=
  physicalInterfaceMatchingFiber_unperturbedBudgetIdentity

/-- **`prop:ising-joint-cutoff#normalization`** (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]) from the proved area moment
and fiber identity; the only remaining premise is `RootedPolymerConvergenceInput`. -/
theorem isingJointCutoffNormalization_of_polymerConvergence
    (hPolymer : RootedPolymerConvergenceInput) :
    IsingJointCutoffNormalizationStatement :=
  isingJointCutoffNormalization_of_energyMoment_and_matchingFiber
    isingUnperturbedEnergyMoment_proved
    isingUnperturbedMatchingFiberBudgetIdentity_proved hPolymer

/-- `ising_gff_limits_of_interface_statements` with the two premises (`hAreaMoment`,
`hFiber`) discharged. The conclusion is the frozen `ising_gff_limits` statement, byte for byte. -/
theorem ising_gff_limits_of_interface_statements_of_polymer
    (hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily)
    (hTails : InterfaceDisplacementTailStatement)
    (hReconstruction : InterfaceReconstructionAfterDisplacementsStatement)
    (hPolymer : RootedPolymerConvergenceInput)
    (hParity : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  ising_gff_limits_of_interface_statements hRg hTails hReconstruction
    isingUnperturbedEnergyMoment_proved isingUnperturbedMatchingFiberBudgetIdentity_proved
    hPolymer hParity hBulk θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end TiltedIsing.Impl.Transfer
end
