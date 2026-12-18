-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditional
public import TiltedIsing.Impl.Transfer.InterfaceTheoremReconstructionSteps
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalPerturbation
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoffAssembly
public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalNormalizationAssembly

import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationRealization
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal

/-! # The Ising height limit from the perturbed interface contracts -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising TiltedIsing.Impl.RGExternalDraft

/-- The perturbed-interface reconstruction and diagonal RG data give
the Ising single-surface height limit, the proof of Theorem 6.4 [`thm:ising-gff-complete`]. The contact
realization transports the actual rooted finite-volume laws. -/
theorem isingSingleSurfaceHeightLimit_of_interface_statements
    (hPolymer : RootedPolymerConvergenceInput)
    (hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily)
    (hTails : InterfaceDisplacementTailStatement)
    (hReconstruction : InterfaceReconstructionAfterDisplacementsStatement)
    (hParity : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) :
    IsingSingleSurfaceHeightLimitStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂ Θ hΘ
  let U := isingEffectiveInterfacePerturbation hPolymer
  obtain ⟨βContact, hContactβ⟩ :=
    interfacePerturbedRootedHeightLaw_eq_isingSingleSurfaceHeightLaw (isingContactRealization hPolymer)
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro p (hp : p ∈ K)
    rw [Set.mem_singleton_iff.mp hp]
    exact ⟨hθ₁, hθ₂⟩
  obtain ⟨βRg, _, hRgβ⟩ := hRg U hParity hBulk K hK
  obtain ⟨βDec, _, hDecβ⟩ := interfaceLocalDecoding_of_jointLimit U K hK
  obtain ⟨C, c, _η, βTail, hC, hc, _hη, _hβTail, hTailβ⟩ := hTails U K hK
  refine ⟨max (max βContact βRg) (max βDec βTail), fun β hβ hthreshold => ?_⟩
  obtain ⟨hContactRg, hDecTail⟩ := max_le_iff.mp hthreshold
  obtain ⟨hContactLe, hRgLe⟩ := max_le_iff.mp hContactRg
  obtain ⟨hDecLe, hTailLe⟩ := max_le_iff.mp hDecTail
  have hθ : (θ₁, θ₂) ∈ K := by simp [K]
  obtain ⟨μJ, hJoint, _⟩ := (hRgβ β hRgLe).2 θ₁ θ₂ hθ Θ hΘ
  rcases hJoint with ⟨hJointLocal, hJointMixing, hHorizontal, hPlanar, _, L,
    hMix, _, hBase, aU, AD, Ld, hDiag, _, _, hD2, hDiagonalGff⟩
  have hDecoder := hDecβ β hDecLe θ₁ θ₂ hθ Θ hΘ μJ hJointLocal hJointMixing hPlanar
  have hTail := (hTailβ β hTailLe θ₁ θ₂ hθ Θ hΘ).2 μJ hJointLocal hJointMixing
    hPlanar hDecoder
  obtain ⟨μφ, hμφ, Q, _, hQfst, hSlopes, hDisplacement, hDisplacement2, hInt,
      hRootLocal, _, _⟩ :=
    hReconstruction U β θ₁ θ₂ hβ hθ₁ hθ₂ Θ hΘ μJ hJointLocal hJointMixing
      hPlanar hHorizontal hDecoder C c hC hc hTail L hMix hBase
  let μ : ProbabilityMeasure (ℤ × ℤ → ℤ) := Q.map hmsosPhysicalRootedHeight
  have hEq : ∀ᶠ n : ℕ+ in atTop,
      interfaceCanonicalRootedHeightLawSequence U β Θ n =
        isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2 := by
    filter_upwards [eventually_atTop.2 ⟨3, fun n hn => hn⟩] with n hn
    have hn' : 3 ≤ (n : ℕ) := hn
    have heq := hContactβ β hContactLe
      n (Θ n).1 (Θ n).2 hn' _ (interfaceCanonicalReference_compatible n (Θ n).1 (Θ n).2)
    simpa only [interfaceCanonicalRootedHeightLawSequence, dif_pos hn'] using heq
  have hLocal : ConvergesLocally
      (fun n => isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) μ :=
    fun A η => (hRootLocal A η).congr' (hEq.mono (fun _ heq =>
      congrArg (fun law : Measure (ℤ × ℤ → ℤ) => law {h | ∀ x ∈ A, h x = η x}) heq))
  have hφ0 : ∀ᵐ p ∂(Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))), p.1 0 = 0 := by
    have hae := interfacePalmReferenceHeight_zero_ae L
    rw [← hμφ, ← hQfst, ae_map_iff measurable_fst.aemeasurable
      interfaceMeasurableSet_eval_zero] at hae
    exact hae
  have hCommon := interfaceCommonLiftHeight_integrable Q hφ0 hDisplacement2 hInt
  have hμInt (x : ℤ × ℤ) :
      Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact hInt x
  obtain ⟨s, hs, A, hGff⟩ := isingPhysicalHeightGff_of_interfaceCoupling L hMix hD2 μφ hμφ
    hSlopes Q hQfst hDisplacement hDisplacement2 aU AD Ld hDiag hDiagonalGff.1
  exact ⟨μ, hLocal, hμInt, s, hs, A, interfaceHasGFFScalingLimit_selfRoot Q hCommon s A hGff⟩

/-- The frozen Ising height conclusion from the actual-law K4 contracts, the
Ising contact realization and the Ising cutoff comparison. -/
theorem ising_gff_limits_of_interface_statements
    (hRg : InterfaceCoefficientRgApplicationStatement interfaceJointLawFamily)
    (hTails : InterfaceDisplacementTailStatement)
    (hReconstruction : InterfaceReconstructionAfterDisplacementsStatement)
    (hAreaMoment : IsingUnperturbedEnergyMomentStatement)
    (hFiber : IsingUnperturbedMatchingFiberBudgetIdentity)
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
  ising_gff_limits_of_singleSurfaceHeight_and_cutoff
    (isingSingleSurfaceHeightLimit_of_interface_statements
      hPolymer hRg hTails hReconstruction hParity hBulk)
    (isingJointCutoffHeight_of_rootedInterface
      (isingJointCutoffRootedInterface_of_normalization
        (isingJointCutoffNormalization_of_energyMoment_and_matchingFiber
          hAreaMoment hFiber hPolymer))) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end TiltedIsing.Impl.Transfer
end
