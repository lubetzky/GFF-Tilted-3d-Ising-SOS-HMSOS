-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOuterInsertion
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryDefectRebase
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterBox

/-! # First inverse sorting stage of two independent auxiliary histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i j : Fin 3} {τ : Cube → Bool}

/-- The combined patch preserves each transverse order shared by its member states
and its reference. Both endpoint spins of a bond touching a support read one state. -/
theorem cylCombine_antitone_of_members
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hτ : AntitoneIn j τ) (hStates : ∀ d ∈ F, AntitoneIn j d.configuration) :
    AntitoneIn j (combineCylAxisDefectFamily P i τ F hF) := by
  intro c
  let b : Bond := (c, j)
  have hstep : stepCube c j = b.1 + TiltedIsing.unitVec b.2 := by
    fin_cases j <;> ext <;> simp [b, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  by_cases h : ∃ d ∈ F, axisPlanePoint i b.1 ∈ cylAxisSupportLift P i d.support ∨
      axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hb⟩ := h
    rw [hstep, combineCylAxisDefectFamily_eq_of_others_absent F hF d hd _
      (fun e he hne => (cylSeparated_defects_avoid_incident_face F hF d e hd he hne.symm b hb).2),
      combineCylAxisDefectFamily_eq_of_others_absent F hF d hd c
        (fun e he hne => (cylSeparated_defects_avoid_incident_face F hF d e hd he hne.symm b hb).1)]
    simpa only [hstep] using hStates d hd c
  · rw [hstep, combineCylAxisDefectFamily_eq_off_support F hF _
      (fun d hd hc => h ⟨d, hd, Or.inr hc⟩),
      combineCylAxisDefectFamily_eq_off_support F hF c (fun d hd hc => h ⟨d, hd, Or.inl hc⟩)]
    simpa only [hstep] using hτ c

private theorem cylDefect_antitone_of_combination
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F)
    (d : CylAxisDefect P i τ) (hd : d ∈ F) (hτ : AntitoneIn j τ)
    (hFull : AntitoneIn j (combineCylAxisDefectFamily P i τ F hF)) :
    AntitoneIn j d.configuration := by
  have he : cylSingleRebase d τ = d.configuration := by
    funext c
    rw [cylSingleRebase_apply]
    split_ifs with hc
    · rfl
    · exact (cylDefect_eq_off_support d c hc).symm
  rw [← he]
  exact cylRebase_antitone_of_neighborhood_eq hF (cylSingletonSeparated d)
    (Finset.singleton_subset_iff.mpr hd) hτ hFull (fun _ _ _ _ => rfl)

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- The intermediate configuration of the binary union reads the union of the
actual first-stage states. -/
def auxiliaryUnionIntermediate : Cube → Bool :=
  combineCylAxisDefectFamily Pₛ 0 ref (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects)
    (auxiliaryOuterFamily_union_separated X Y h)

/-- The combined intermediate configuration preserves both transverse orders. -/
theorem auxiliaryUnionIntermediate_orders :
    AntitoneIn 1 (auxiliaryUnionIntermediate X Y h) ∧
      AntitoneIn 2 (auxiliaryUnionIntermediate X Y h) := by
  have key (j : Fin 3) (hX : AntitoneIn j X.history.lower.intermediate)
      (hY : AntitoneIn j Y.history.lower.intermediate) :
      AntitoneIn j (auxiliaryUnionIntermediate X Y h) := by
    have hRef := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) j
    apply cylCombine_antitone_of_members _ _ hRef
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · apply cylDefect_antitone_of_combination _ X.history.lower.outerSeparated d hd hRef
      rw [← X.history.lower.intermediateIsPatch]
      exact hX
    · apply cylDefect_antitone_of_combination _ Y.history.lower.outerSeparated d hd hRef
      rw [← Y.history.lower.intermediateIsPatch]
      exact hY
  have hX := planarHistory_hmsos_orders _ X.history.lower.intermediateHmsos
  have hY := planarHistory_hmsos_orders _ Y.history.lower.intermediateHmsos
  exact ⟨key 1 hX.1 hY.1, key 2 hX.2 hY.2⟩

private theorem auxiliaryUnionIntermediate_choice (c : Cube) :
    auxiliaryUnionIntermediate X Y h c = ref c ∨
      auxiliaryUnionIntermediate X Y h c = X.history.lower.intermediate c ∨
      auxiliaryUnionIntermediate X Y h c = Y.history.lower.intermediate c := by
  let F := X.history.lower.outerDefects ∪ Y.history.lower.outerDefects
  by_cases hm : ∃ d ∈ F, axisPlanePoint 0 c ∈ cylAxisSupportLift Pₛ 0 d.support
  · obtain ⟨d, hd, hc⟩ := hm
    have he := combineCylAxisDefectFamily_eq_on_support F
      (auxiliaryOuterFamily_union_separated X Y h) d hd c hc
    right
    rcases Finset.mem_union.mp hd with hdX | hdY
    · rw [X.history.lower.intermediateIsPatch]
      exact Or.inl (he.trans (combineCylAxisDefectFamily_eq_on_support _
        X.history.lower.outerSeparated d hdX c hc).symm)
    · rw [Y.history.lower.intermediateIsPatch]
      exact Or.inr (he.trans (combineCylAxisDefectFamily_eq_on_support _
        Y.history.lower.outerSeparated d hdY c hc).symm)
  · exact Or.inl (combineCylAxisDefectFamily_eq_off_support F
      (auxiliaryOuterFamily_union_separated X Y h) c (fun d hd hc => hm ⟨d, hd, hc⟩))

private theorem auxiliaryUnionIntermediate_ends (j : Fin 3)
    (hRef : HasFiberEnds j ref) (hX : HasFiberEnds j X.history.lower.intermediate)
    (hY : HasFiberEnds j Y.history.lower.intermediate) :
    HasFiberEnds j (auxiliaryUnionIntermediate X Y h) := by
  let R := auxiliaryUnionIntermediate X Y h
  let a := fun c => if R c = X.history.lower.intermediate c then
    X.history.lower.intermediate c else Y.history.lower.intermediate c
  have he : HasFiberEnds j a := by
    apply hasFiberEnds_of_two_choices hX hY
    intro
    unfold a
    split_ifs <;> simp
  apply hasFiberEnds_of_two_choices hRef he
  intro c
  rcases auxiliaryUnionIntermediate_choice X Y h c with hc | hc | hc
  · exact Or.inl hc
  · have hc' : R c = X.history.lower.intermediate c := hc
    exact Or.inr (hc'.trans (ite_eq_left hc').symm)
  · by_cases ht : R c = X.history.lower.intermediate c
    · exact Or.inr (ht.trans (ite_eq_left ht).symm)
    · exact Or.inr (hc.trans (ite_eq_right ht).symm)

/-- The combined outer patch is an admissible HMSOS intermediate surface
on the matching cylinder. It also has the active inner sorting ends. -/
theorem auxiliaryUnionIntermediate_valid
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    CylSurface Pₛ (auxiliaryUnionIntermediate X Y h) ∧
      IsHMSOSSurface (auxiliaryUnionIntermediate X Y h) ∧
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 →
        HasFiberEnds 1 (auxiliaryUnionIntermediate X Y h)) := by
  have hEnds := auxiliaryUnionIntermediate_ends X Y h 2
    (auxiliaryReference_hasFiberEnds S 2 hS.ne')
    (hasFiberEndsTwo_iff.mpr X.history.lower.intermediatePeriodic.2)
    (hasFiberEndsTwo_iff.mpr Y.history.lower.intermediatePeriodic.2)
  have hp : CylPeriodic Pₛ (auxiliaryUnionIntermediate X Y h) := by
    rw [auxiliaryUnionIntermediate, ← auxiliaryRebase_sameReference]
    exact cylRebase_periodic_of_periodic _ _ (auxiliaryReference_periodic S)
  have hord := auxiliaryUnionIntermediate_orders X Y h
  refine ⟨⟨hp, hasFiberEndsTwo_iff.mp hEnds⟩, ⟨?_, columnHeight_antitone_x2 _ hEnds hord.1⟩, ?_⟩
  · exact isGraphConfiguration_of_antitone2_ends hord.2 (hasFiberEndsTwo_iff.mp hEnds)
  · intro hN
    exact auxiliaryUnionIntermediate_ends X Y h 1 (auxiliaryReference_hasFiberEnds S 1 hN)
      (X.innerStep.2 hN).2.1 (Y.innerStep.2 hN).2.1

end
end TiltedIsing.Impl.Interface
