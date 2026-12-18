-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveFatWitness
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementNode
import Mathlib.Tactic

/-! # Exact interface-budget witness input of the primitive tail -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

/--
On each compact positive slope set, for large inverse temperature and
then sufficiently large compatible sectors, the actual image measure of
a rooted witness of size at least `s` is bounded by
`C * exp (-c * max s B_I)`. The witness family and the image measure use
the same perturbation `U`.
-/
def InterfaceActualInteractingWitnessTailStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
        interfaceInteractingWitnessProbability U (interfaceSixClassFamily U) β hn x s ≤
          C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))

/-- The primitive group tail from the actual interacting witness datum
on the matching image measure and the proved thin and fat estimates. -/
theorem interfaceActualPrimitiveGroupTail_of_actualWitnessTail
    (hRG : InterfaceActualInteractingWitnessTailStatement) :
    InterfaceActualPrimitiveGroupTailStatement := by
  intro C₀ U K hK
  obtain ⟨C, c, β₁, hC, hc, hRG'⟩ := hRG U K hK
  obtain ⟨β₂, hfat'⟩ := interfacePrimitiveFatWitness U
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
  have hW : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≤
      ENNReal.ofReal (C * Real.exp (-c * max (s : ℝ) (interfaceHistoryBudget β))) := by
    have h := hN₁ n Θ₁ Θ₂ hN₁' hslopes hn x s hs
    change (interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s)).toReal ≤ _ at h
    have hf : interfaceImageMeasure U β hn (interfacePrimitiveWitnessEvent U β x s) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans (interfaceImageMeasure_univ_le_one U β hn))
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal h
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

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The finite-volume displacement tails and fixed-radius limit tails use
the same constants on compact positive slope sets. The upstream input
is the exact interacting witness tail at the interface budget on the
actual matching image law. Horizontal conditioning and the passage to
the limit are supplied by `interfaceDisplacementTails_of_primitiveGroup`.
-/
theorem interfaceDisplacementTails_of_actualWitnessTail
    (hRG : InterfaceActualInteractingWitnessTailStatement) :
    InterfaceDisplacementTailStatement :=
  interfaceDisplacementTails_of_primitiveGroup
    (interfaceActualPrimitiveGroupTail_of_actualWitnessTail hRG)

end TiltedIsing.Impl.Transfer
end
