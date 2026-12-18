-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveGroupDeletion
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionWeights
import Mathlib.Tactic

/-! # Specified-group probability under the complete interface law

The complete history law charges the contact
variation across one group deletion and sums over its injective image.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal symmDiff TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ}

section

variable (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

local notation "groups" => interfaceHistoryGroups (interfaceWitnessEnlargement U β M)
local notation "Group" => Finset (Finset (InterfaceAtomOf M))
local notation "weight" => interfacePerturbedCompleteHistoryWeight U β hn (Subtype.val M) (Subtype.property M) (fun _ => True)
local notation "ε" => U.normC * Real.exp (-U.normc * β)
local notation "pattern" => mixedFamilyPattern (interfaceWitnessEnlargement U β M)

/-- Weight comparison for one complete primitive group. The change-count
bound is used with the triangle footprint and hence a prefactor of four
times the number of reference lozenges. -/
theorem interfacePrimitiveGroupWeight_le_of_delete (hβ : U.threshold ≤ β) (G : Group)
    (X : {X : InterfaceHistoryOf M // G ∈ groups X}) :
    weight X.1 ≤ ENNReal.ofReal
        (Real.exp (4 * ε * (pattern G).card - (β - ε) * interfacePerturbedGroupEnergy G)) *
      weight (interfacePrimitiveGroupDelete U β M G X) := by
  let Y := interfacePrimitiveGroupDelete U β M G X
  let world := interfacePhysicalContactWorld U hn M.1
  let I := interfacePhysicalContactFaces U hn M.1 M.2 X.1.periodicInterface
  let J := interfacePhysicalContactFaces U hn M.1 M.2 Y.periodicInterface
  let K := interfacePhysicalContactFaces U hn M.1 M.2 (interfaceReferenceSurface M)
  have hE : InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (interfaceWitnessEnlargement U β M) :=
    ⟨interfaceWitnessEnlargement_cover U β M,
      interfaceWitnessEnlargement_subset_reference U β M,
      interfaceWitnessEnlargement_connected U β M⟩
  have hcard := interfaceGroupContactChange'_card_le U hn M.1 M.2 hE X.1 X.2
  rw [interfaceFaceFootprint_card_of_reference (sosPhysicalImageReference_monotone M)
    (fun q hq => interfaceGroupPattern_mem_reference hE G hq), Nat.cast_mul] at hcard
  have hdiff : I ∆ J = interfaceGroupContactChange' U hn M.1 M.2 G :=
    interfacePrimitiveGroupDelete_contactFaces U β M hn G X
  let contact := restrictedContactEnergy U.family β world (fun _ => True)
  have hvar := (interfaceContactVariation U.family U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNorm β hβ world
    (fun _ => True) (fun _ => True) I J).2.2.1
  change |contact I - contact J| ≤ ((((I \ J) ∪ (J \ I)).card : ℕ) : ℝ) * ε at hvar
  rw [← Finset.symmDiff_def, hdiff] at hvar
  have hε : 0 ≤ ε := mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have hv := (le_abs_self _).trans (hvar.trans (mul_le_mul_of_nonneg_right hcard hε))
  change ENNReal.ofReal (Real.exp (-β * X.1.excess + (contact I - contact K))) ≤
    ENNReal.ofReal (Real.exp _) *
      ENNReal.ofReal (Real.exp (-β * Y.excess + (contact J - contact K)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hEx : X.1.excess = Y.excess + interfacePerturbedGroupEnergy G :=
    interfacePrimitiveGroupDelete_excess U β M G X
  rw [hEx]
  have hcontact : contact I - contact J ≤
      (4 * (pattern G).card + interfacePerturbedGroupEnergy G) * ε := by
    refine hv.trans_eq ?_
    push_cast
    ring
  calc
    _ = (-β * Y.excess + (contact J - contact K)) +
        (contact I - contact J - β * interfacePerturbedGroupEnergy G) := by ring
    _ ≤ (-β * Y.excess + (contact J - contact K)) +
        ((4 * (pattern G).card + interfacePerturbedGroupEnergy G) * ε -
          β * interfacePerturbedGroupEnergy G) :=
      add_le_add le_rfl (sub_le_sub_right hcontact _)
    _ = _ := by ring

/-- The complete conditional law of a specified group is bounded by its
deletion weight, including the contact energy on both histories. -/
theorem interfaceSpecifiedGroupProbability_le_of_delete (hβ : U.threshold ≤ β) (G : Group)
    (h0 : interfaceCompleteHistoryNormalizer U β hn M ≠ 0)
    (htop : interfaceCompleteHistoryNormalizer U β hn M ≠ ∞) :
    interfaceCompleteHistoryMeasure U β hn M {X | G ∈ groups X} ≤ ENNReal.ofReal
      (Real.exp (4 * ε * (pattern G).card - (β - ε) * interfacePerturbedGroupEnergy G)) := by
  let E : Set (InterfaceHistoryOf M) := {X | G ∈ groups X}
  let a := ENNReal.ofReal
    (Real.exp (4 * ε * (pattern G).card - (β - ε) * interfacePerturbedGroupEnergy G))
  let Z := interfaceCompleteHistoryNormalizer U β hn M
  have hE : MeasurableSet E := trivial
  change interfaceCompleteHistoryMeasure U β hn M E ≤ a
  unfold interfaceCompleteHistoryMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ hE, smul_eq_mul]
  have hterm (X : InterfaceHistoryOf M) : (weight X • Measure.dirac X) E =
      E.indicator (fun X => weight X) X := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' X hE]
    by_cases h : X ∈ E <;> simp [h, Set.indicator]
  simp_rw [hterm]
  rw [← tsum_subtype]
  change Z⁻¹ * (∑' X : E, weight X.1) ≤ a
  have hsum : (∑' X : E, weight X.1) ≤ a * Z := calc
    _ ≤ ∑' X : E, a * weight (interfacePrimitiveGroupDelete U β M G X) :=
      ENNReal.tsum_le_tsum (interfacePrimitiveGroupWeight_le_of_delete U β hn M hβ G)
    _ = a * (∑' X : E, weight (interfacePrimitiveGroupDelete U β M G X)) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl
      (ENNReal.tsum_comp_le_tsum_of_injective (interfacePrimitiveGroupDelete_injective U β M G)
        (fun X => weight X))
  calc
    _ ≤ Z⁻¹ * (a * Z) := mul_le_mul' le_rfl hsum
    _ = a := by rw [← mul_assoc, mul_comm Z⁻¹ a, mul_assoc, ENNReal.inv_mul_cancel h0 htop, mul_one]

end

end TiltedIsing.Impl.Transfer
end
