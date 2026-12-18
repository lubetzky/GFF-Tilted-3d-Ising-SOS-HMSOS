-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget

/-! # Energy factorization over the overlap blocks of an auxiliary history -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- The excess on the matching cylinder is the sum of the three stage-local defect
excesses, with an empty sum in each inactive sorting direction. -/
theorem auxiliaryHistory_excess_eq_defectSums {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    X.history.excess =
      (∑ d : CylHistoryDefect X.history.lower, cylHistoryDefectExcess X.history.lower d) +
        ∑ d : ↥X.history.verticalDefects,
          ((cylEnergy (auxiliaryPeriodMap S) d.val.configuration : ℝ) -
            cylEnergy (auxiliaryPeriodMap S) X.history.lower.finalSurface) := by
  let P := auxiliaryPeriodMap S
  let R := auxiliaryReference S
  let h := X.history.lower
  have ho := cylFamilyEnergyAdd_or_empty
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0)
    (P := P) (i := 0) (R := R) (fun ha =>
      cylFamilyEnergyAdd_of (cylRotNoVerticalPeriod_auxiliary S 0 (Nat.pos_of_ne_zero ha))
        (cylRotFiniteIndex_auxiliary S 0 (Nat.pos_of_ne_zero ha))
        (auxiliaryReference_periodic S) (auxiliaryReference_hasFiberEnds S 0 ha)
        (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0))
    h.outerDefects h.outerSeparated h.outerSupportsNonempty
    X.lowerAdmissible.2.1 X.lowerAdmissible.1
  have hi := cylFamilyEnergyAdd_or_empty
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (P := P) (i := 1) (R := h.intermediate) (fun ha =>
      cylFamilyEnergyAdd_of (cylRotNoVerticalPeriod_auxiliary S 1 (Nat.pos_of_ne_zero ha))
        (cylRotFiniteIndex_auxiliary S 1 (Nat.pos_of_ne_zero ha))
        h.intermediatePeriodic.1 (X.innerStep.2 ha).2.1
        (antitoneIn1_of_hmsosSurface h.intermediateHmsos))
    h.innerDefects h.innerSeparated h.innerSupportsNonempty
    (fun ha => (X.innerStep.2 ha).2.2) X.lowerAdmissible.2.2.1
  rw [← h.intermediateIsPatch] at ho
  rw [← h.finalIsPatch] at hi
  have hLower : h.excess =
      ∑ d : CylHistoryDefect h, cylHistoryDefectExcess h d := by
    rw [CylTwoStepHistory.excess, ho, hi, Fintype.sum_sum_type]
    simp only [cylHistoryDefectExcess, Sum.elim_inl, Sum.elim_inr]
    exact congrArg₂ (· + ·)
      (Finset.sum_coe_sort h.outerDefects (fun d =>
        (cylEnergy P d.configuration : ℝ) - cylEnergy P R)).symm
      (Finset.sum_coe_sort h.innerDefects (fun d =>
        (cylEnergy P d.configuration : ℝ) - cylEnergy P h.intermediate)).symm
  by_cases hv : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2
  · rw [X.history.excess_eq_sum (cylNoVerticalPeriod_auxiliary S hv)
      (cylFiniteIndex_auxiliary S hv), hLower]
    exact congrArg ((∑ d : CylHistoryDefect h, cylHistoryDefectExcess h d) + ·)
      (Finset.sum_coe_sort X.history.verticalDefects (fun d =>
        (cylEnergy P d.configuration : ℝ) - cylEnergy P h.finalSurface)).symm
  · have hEmpty := X.verticalIdentityOfInactive (Nat.eq_zero_of_not_pos hv)
    have hInterface : X.history.interface = h.finalSurface := by
      rw [X.history.interfaceIsPatch]
      funext c
      simp [combineCylAxisDefectFamily, hEmpty, h]
    rw [X.history.excess_eq_stages, hInterface, sub_self, add_zero, hLower]
    let _ : IsEmpty (↥X.history.verticalDefects) := Finset.isEmpty_coe_sort.mpr hEmpty
    have hzero : (∑ d : ↥X.history.verticalDefects, ((cylEnergy P d.val.configuration : ℝ) -
        cylEnergy P h.finalSurface)) = 0 := Finset.sum_of_isEmpty _
    rw [hzero, add_zero]

/-- Summing the allocated excess over the actual expanded-footprint blocks recovers the
total surface excess on that matching's cylinder (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryHistory_excess_eq_expandedComponents {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    X.history.excess = ∑ K ∈ auxiliaryHistoryExpandedComponents X,
      ∑ B ∈ K, (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).2 := by
  let h := X.history.lower
  let F := X.history.verticalDefects
  let e := fun B : AuxiliaryHistoryBaseComponent X => (cylInterfaceBaseFootprintComponents h F B).2
  have hp := auxiliaryHistoryExpandedComponents_isOverlapPartition X
  have hd : (↑(auxiliaryHistoryExpandedComponents X) : Set (Finset (AuxiliaryHistoryBaseComponent X))).PairwiseDisjoint id := by
    intro K hK K' hK' hne
    apply Finset.disjoint_left.mpr
    intro B hB hB'
    exact (hp.2.2 hK hK' hne B hB B hB').1 rfl
  change X.history.excess = ∑ K ∈ auxiliaryHistoryExpandedComponents X, ∑ B ∈ id K, e B
  rw [← Finset.sum_biUnion hd, hp.1]
  change X.history.excess =
    ∑ B : AuxiliaryHistoryBaseComponent X, ∑ d : CylInterfaceBaseObject h F,
      if d ∈ B.supp then cylInterfaceBaseObjectExcess h F d else 0
  rw [Finset.sum_comm]
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Fintype.sum_ite_eq]
  rw [Fintype.sum_sum_type]
  simp only [cylInterfaceBaseObjectExcess, Sum.elim_inl, Sum.elim_inr]
  unfold cylHistoryComponentExcess
  rw [Finset.sum_comm (s := (Finset.univ : Finset (cylHistoryOverlapGraph h).ConnectedComponent))]
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Fintype.sum_ite_eq]
  exact auxiliaryHistory_excess_eq_defectSums X

/-- The unmarked Boltzmann factor of an actual auxiliary history factors over its
expanded-footprint blocks, before contact marks are attached. -/
theorem auxiliaryHistory_boltzmann_eq_expandedComponents {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (t : ℝ) :
    Real.exp (-t * X.history.excess) = ∏ K ∈ auxiliaryHistoryExpandedComponents X,
      Real.exp (-t * ∑ B ∈ K,
        (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).2) := by
  conv_lhs => rw [auxiliaryHistory_excess_eq_expandedComponents X]
  rw [Finset.mul_sum, Real.exp_sum]

end
end TiltedIsing.Impl.Interface
