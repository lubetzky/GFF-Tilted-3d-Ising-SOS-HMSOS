-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceCoupling
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceSamplingStationarity

/-! # The coupling is the normalized diagonal history law

Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`].  The pairs `(M, X)` of a physical tiling
and a complete history over its reference form the carrier `Σ M, InterfaceHistoryOf M`; it is
equivalent to the carrier of diagonal histories `Σ M, PhysicalInterfaceMatchingHistoryFiber M` of the
sampling correspondence (`Transfer/PhysicalInterfaceSamplingStationarity.lean`), by the equivalence of
a matching history with the complete history over the reference
(`physicalInterfaceCompleteHistoryEquiv`).  This file proves that the weight of a diagonal history
`exp(-β(A(I)-N₀)+U(I))` is the pair weight `interfacePairWeight` (the reference weight of `M` times
the complete history weight of `X`), that the total mass of the image weights is the partition of
the diagonal history law, and hence that every mass of `interfaceCoupling` is the normalized
diagonal weight of the corresponding diagonal histories.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The weight of the interface of a complete history over the reference of `M` is the pair weight
(the factorization of eq. (4.5) [`eq:interface-image-weight`], through the complete history law,
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the term-wise form of `interfaceImageWeight_eq_reference_mul_normalizer`). -/
theorem interfacePerturbedWeight_interface_eq_pairWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) :
    interfacePerturbedWeight U β hn M.1 M.2
        (⟨X.interface, X.interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n Θ₁ Θ₂) =
      interfacePairWeight U β hn M X := by
  unfold interfacePerturbedWeight interfacePairWeight interfaceReferenceWeight
    interfacePerturbedCompleteHistoryWeight interfacePerturbedRelativeHistoryWeight
  rw [interfaceRestrictedContactEnergy_true, interfaceRestrictedContactEnergy_true,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  have hE : (TiltedIsing.isingEnergy n X.interface : ℝ) = X.excess +
      TiltedIsing.isingEnergy n (interfaceReferenceSurface M).1 := by
    unfold CompleteInterfaceHistory.excess
    ring
  have hp : UnboundedBubbleFreeInterface.periodicSurface
      (⟨X.interface, X.interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n Θ₁ Θ₂) =
      X.periodicInterface := rfl
  rw [hp, hE]
  ring

/-- The carrier of pairs `(M, X)` is the carrier of diagonal histories. -/
def interfacePairEquiv (n Θ₁ Θ₂ : ℕ+) :
    (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) ≃
      PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ :=
  Equiv.sigmaCongrRight fun M => (physicalInterfaceCompleteHistoryEquiv M).symm

/-- The weight of the diagonal history of a pair is the pair weight. -/
theorem physicalInterfaceDiagonalHistoryWeight_pairEquiv {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) :
    physicalInterfaceDiagonalHistoryWeight U β hn (interfacePairEquiv n Θ₁ Θ₂ p) =
      interfacePairWeight U β hn p.1 p.2 := by
  obtain ⟨M, X⟩ := p
  obtain ⟨A, rfl⟩ := (physicalInterfaceCompleteHistoryEquiv M).surjective X
  have hp : interfacePairEquiv n Θ₁ Θ₂ ⟨M, physicalInterfaceCompleteHistoryEquiv M A⟩ = ⟨M, A⟩ := by
    simp [interfacePairEquiv]
  rw [hp, ← interfacePerturbedWeight_interface_eq_pairWeight U β hn M]
  rfl

/-- The total mass of the image weights is the partition function of the diagonal history law. -/
theorem interfaceImageTotal_eq_diagonalPartition {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) :
    interfaceImageTotal U β n Θ₁ Θ₂ hn =
      physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn := by
  unfold physicalInterfaceDiagonalHistoryPartitionENN interfaceImageTotal
  change _ = ∑' P : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalInterfaceMatchingHistoryFiber M,
      interfacePerturbedWeight U β hn P.1.1 P.1.2 P.2.2.1
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun M => ?_
  exact (physicalInterface_matchingHistoryFiberWeight_eq U β hn M).symm

/-- **Every mass of the coupling is the normalized weight of the diagonal histories**: the sum over
the carrier of diagonal histories of the diagonal weights, restricted to the histories whose pair
reading lies in `B`. -/
theorem interfaceCouplingOf_apply_diagonal {C₀ : ℕ} (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) → InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧ interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (B : Set (InterfaceJointLimitConfiguration × InterfacePhysicalHistory))
    (hB : MeasurableSet B) :
    interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) r U β hn B =
      (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)⁻¹ *
        ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
          if (let p := (interfacePairEquiv n Θ₁ Θ₂).symm D; interfacePairReadWith r U β p.1 p.2) ∈ B then
            physicalInterfaceDiagonalHistoryWeight U β hn D else 0 := by
  rw [interfaceCouplingOf_apply r U β hn hZ B hB, interfaceImageTotal_eq_diagonalPartition]
  congr 1
  calc (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, ∑' X : InterfaceHistoryOf M,
        if interfacePairReadWith r U β M X ∈ B then interfacePairWeight U β hn M X else 0)
      = ∑' p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M),
        if interfacePairReadWith r U β p.1 p.2 ∈ B then interfacePairWeight U β hn p.1 p.2 else 0 :=
        (ENNReal.tsum_sigma' (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) =>
          if interfacePairReadWith r U β p.1 p.2 ∈ B then interfacePairWeight U β hn p.1 p.2 else 0)).symm
    _ = ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
        if (let p := (interfacePairEquiv n Θ₁ Θ₂).symm D; interfacePairReadWith r U β p.1 p.2) ∈ B then
          physicalInterfaceDiagonalHistoryWeight U β hn D else 0 := by
        rw [← (interfacePairEquiv n Θ₁ Θ₂).tsum_eq]
        refine tsum_congr fun p => ?_
        rw [Equiv.symm_apply_apply, physicalInterfaceDiagonalHistoryWeight_pairEquiv]

end

end TiltedIsing.Impl.Transfer

end
