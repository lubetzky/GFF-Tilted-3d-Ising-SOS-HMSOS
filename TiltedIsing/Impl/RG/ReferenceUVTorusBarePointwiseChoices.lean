-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
public import TiltedIsing.Impl.RG.FirstTreesActualChoices
import TiltedIsing.Impl.RG.FirstTreesBalancedChoices
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Balanced retained selections in the complete bare cumulant

The complete density words select each fast or surviving slot once.
An exterior readout at degree f keeps precisely the retained subsets
used by the spatial coefficient family.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The black slots of the complete ordered density words. -/
@[expose] noncomputable def referenceUV_bareSlotBlack (r q : ℕ) (i : ReferenceUVBareSlot r q) : Bool :=
  decide (((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i).2.val % 2 = 0)

private theorem bareRole_eq_choiceRole (r q : ℕ) (s : Finset (ReferenceUVBareSlot r q)) :
    referenceUV_bareRole s = firstTreeChoiceRole (referenceUV_bareSlotBlack r q) sᶜ := by
  classical
  funext i
  by_cases hi : i ∈ s <;>
    simp [referenceUV_bareRole, firstTreeChoiceRole, referenceUV_bareSlotBlack, Finset.mem_compl, hi]

private theorem role_cumulant_coord_eq_zero_of_card_ne
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V n)
    (role : Fin n → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin n → Fin m) (e : Fin n → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length) (u : Finset (Fin (2*d)))
    (hu : firstTreeRoleCount role .external ≠ u.card) :
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e))) = 0 := by
  rw [firstTreeBalancedChoice_cumulant C a role h b w e,
    GaussianOccurrenceFamily.physical_tree_expansion _ _ _ _ _
      (firstTreeOccurrenceRelabel_even a _ heven)]
  simp only [map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro H _
  have hz (z : Fin (firstTreeRoleCount role .external) → GeneratorSpace d) :
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ _ z) = 0 :=
    monomialBasis_repr_eq_zero_of_mem_exteriorPower _
      (ExteriorAlgebra.ιMulti_range _ _ ⟨z, rfl⟩) _ hu
  rw [hz, smul_zero]

/-- The pointwise coefficient of the complete bare density cumulant is
the sum over exactly the retained subsets in the spatial coefficient
measure. The surviving probes need not be independent or nonzero. -/
theorem referenceUV_bareCumulant_coord_eq_retainedSelections
    {r q m d : ℕ} [Nonempty (Fin (r+q))]
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : ReferenceUVBareSlot r q → Fin m)
    (E : ReferenceUVBareSlot r q → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (a.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) b w +
        (fun i => (0,E i))))) =
      ∑ s ∈ referenceUV_bareSelections r q u.card,
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) b w E))) := by
  classical
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let p (s : Finset (ReferenceUVBareSlot r q)) :=
    firstTreeRoleCount (referenceUV_bareRole s) .fastWhite =
      firstTreeRoleCount (referenceUV_bareRole s) .fastBlack
  let F (s : Finset (ReferenceUVBareSlot r q)) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) b w E)))
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
    (a.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) b w +
      (fun i => (0,E i))))) = ∑ s ∈ referenceUV_bareSelections r q u.card, F s
  rw [firstTreeActualCoefficient_balanced_choices]
  have he : (∑ S ∈ Finset.univ.filter (fun S =>
      firstTreeRoleCount (firstTreeChoiceRole (referenceUV_bareSlotBlack r q) S) .fastBlack =
      firstTreeRoleCount (firstTreeChoiceRole (referenceUV_bareSlotBlack r q) S) .fastWhite),
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeRoleVectors
          (firstTreeChoiceRole (referenceUV_bareSlotBlack r q) S) b w E)))) =
      ∑ s ∈ Finset.univ.filter p, F s := by
    simp only [Finset.sum_filter]
    let comp : Equiv.Perm (Finset (ReferenceUVBareSlot r q)) :=
      ⟨compl, compl, compl_compl, compl_compl⟩
    rw [← Equiv.sum_comp comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (if firstTreeRoleCount (firstTreeChoiceRole (referenceUV_bareSlotBlack r q) sᶜ) .fastBlack =
        firstTreeRoleCount (firstTreeChoiceRole (referenceUV_bareSlotBlack r q) sᶜ) .fastWhite then _ else 0) =
      if p s then F s else 0
    rw [← bareRole_eq_choiceRole]
    have hr :
        (firstTreeRoleCount (referenceUV_bareRole s) .fastBlack =
          firstTreeRoleCount (referenceUV_bareRole s) .fastWhite) = p s :=
      propext eq_comm
    simp only [hr]
    by_cases hps : p s
    · simp only [hps, ite_true]
      exact congrArg (fun role => (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w E))))
        (bareRole_eq_choiceRole r q s).symm
    · simp only [hps, ite_false]
  change _ = ∑ s ∈ referenceUV_bareSelections r q u.card, F s
  rw [he]
  symm
  apply Finset.sum_subset
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩
  · intro s hs hnot
    have hp := (Finset.mem_filter.mp hs).2
    refine role_cumulant_coord_eq_zero_of_card_ne C a _ hp b w E ?_ u ?_
    · intro i
      simp only [a, jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn]
      unfold referenceUV_bareDegree
      split_ifs <;> decide
    · intro hu
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hu⟩)

end TiltedIsing.Impl.RG
