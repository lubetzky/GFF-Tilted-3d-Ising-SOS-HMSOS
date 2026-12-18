-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveThinTail
import Mathlib.Tactic

/-! # Uniform actual primitive group tail, with the remaining providers

The thin side is uniform over the complete finite
volume histories. The fat side uses the actual six-class family and
its interacting image-law tail.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

/-- The pointwise fat-group witness implication, in the large-torus
regime of the six-class group representation. -/
def InterfacePrimitiveFatWitnessStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀),
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
        ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
          (G : Finset (Finset (InterfaceAtomOf M))),
          G ∈ interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X →
          ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) G →
          ∀ (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
          let P := mixedFamilyPattern (interfaceWitnessEnlargement U β M) G
          x ∈ interfaceFaceFootprint P → s ≤ P.card →
            M ∈ interfacePrimitiveWitnessEvent U β x s

/-- The primitive group tail follows from the two distinct fat-side
inputs, using the actual conditional thin bound and normalized laws. -/
theorem interfaceActualPrimitiveGroupTail_of_fatWitness_and_interactingWitnessTail
    (hfat : InterfacePrimitiveFatWitnessStatement)
    (hRG : ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀),
      InterfaceInteractingWitnessTailStatement (interfaceSixClassFamily U)) :
    InterfaceActualPrimitiveGroupTailStatement := by
  intro C₀ U K hK
  obtain ⟨C, c, β₁, hC, hc, hRG'⟩ := hRG U U K hK
  obtain ⟨β₂, hfat'⟩ := hfat U
  obtain ⟨β₃, hthin⟩ := eventually_atTop.mp (interfacePrimitiveThinMass_le U)
  obtain ⟨β₄, hnorm⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  let C' := max 2 C
  let c' := min (1 / 64 : ℝ) c
  let β₀ := max 1 (max (max β₁ β₂) (max β₃ β₄))
  have hC' : 0 < C' := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hc' : 0 < c' := lt_min (by norm_num) hc
  have hβ₀ : 0 < β₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C', c', β₀, hC', hc', hβ₀, fun β hβ => ?_⟩
  have hβ₁ := ((le_max_left β₁ β₂).trans (le_max_left _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₂ := ((le_max_right β₁ β₂).trans (le_max_left _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₃ := ((le_max_left β₃ β₄).trans (le_max_right _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβ₄ := ((le_max_right β₃ β₄).trans (le_max_right _ _)).trans
    ((le_max_right 1 _).trans hβ)
  have hβpos := hβ₀.trans_le hβ
  obtain ⟨N₁, hN₁⟩ := hRG' β hβ₁
  obtain ⟨N₂, hN₂⟩ := hfat' β hβ₂
  refine ⟨max N₁ N₂, fun n Θ₁ Θ₂ hN hslopes hn x s hs => ?_⟩
  have hN₁' := (le_max_left N₁ N₂).trans hN
  have hN₂' := (le_max_right N₁ N₂).trans hN
  have hprob (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      interfaceCompleteHistoryMeasure U β hn M Set.univ ≤ 1 := by
    have h := hnorm β hβ₄ (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    exact (interfaceCompleteHistoryMeasure_isProbabilityMeasure U β hn M h.1 h.2.1).measure_univ.le
  have hW := interfacePrimitiveWitnessMass_of_interactingWitnessTail U β C c hc.le hn x s
    (hN₁ n Θ₁ Θ₂ hN₁' hslopes hn x (max s ⌈interfaceHistoryBudget β⌉₊)
      (hs.trans (le_max_left _ _))) hC.le
  have hInput : InterfacePrimitiveGroupTailInputs U β (1 / 64) C c hn x s :=
    ⟨fun M => hthin β hβ₃ hn M x s,
      fun M X G hG hf hx hsG => hN₂ n Θ₁ Θ₂ hN₂' M X G hG hf x s hx hsG, hW⟩
  refine (interfacePrimitiveGroupProbability_le_of_tailInputs U β (1 / 64) C c hn x s
    hC.le hprob hInput).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold interfacePhysicalDisplacementTailBound
  rw [max_comm (interfaceHistoryBudget β) (s : ℝ)]
  apply add_le_add
  · apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _) hC'.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg s)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hβpos.le _)
  · apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _) hC'.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
      ((Nat.cast_nonneg s : (0 : ℝ) ≤ s).trans
        (le_max_left (s : ℝ) (interfaceHistoryBudget β)))

end TiltedIsing.Impl.Transfer
end
