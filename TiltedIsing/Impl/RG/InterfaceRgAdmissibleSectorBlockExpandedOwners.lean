-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedMarks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerRebase
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryVerticalNeighborhood
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # The changed-cube part of the expanded footprint by retained owner -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem rebase_ne_iff {L : Type} [AddCommGroup L] {G : L →+ Cube} {i : Fin 3}
    {τ ρ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (hF : CylAxisDefectFamilySeparated F) (c : Cube)
    (hlocal : ∀ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift G i d.support → ρ c = τ c) :
    rebaseCylAxisDefectPatch F hF ρ c ≠ ρ c ↔
      ∃ d ∈ F, d.configuration c ≠ τ c := by
  classical
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift G i d.support
  · obtain ⟨d, hd, hdc⟩ := h
    rw [rebaseCylAxisDefectPatch, if_pos ⟨d, hd, hdc⟩,
      combineCylAxisDefectFamily_eq_on_support F hF d hd c hdc, hlocal d hd hdc]
    constructor
    · exact fun hc => ⟨d, hd, hc⟩
    · rintro ⟨e, he, hc⟩
      by_cases hde : d = e
      · exact hde ▸ hc
      · have hec : axisPlanePoint i c ∈ cylAxisSupportLift G i e.support := by
          rw [← e.supportLiftEq, axisDefectSupport_eq_changedCube_image]
          exact ⟨c, hc, rfl⟩
        exact (hF d hd e he hde _ hdc _ hec (Or.inl rfl)).elim
  · rw [rebaseCylAxisDefectPatch, if_neg h]
    constructor
    · exact fun hc => (hc rfl).elim
    · rintro ⟨d, hd, hc⟩
      exfalso
      apply h
      refine ⟨d, hd, ?_⟩
      rw [← d.supportLiftEq, axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hc, rfl⟩

/-- The base component that retains an outer, inner, or vertical sorting defect. -/
noncomputable def auxiliaryOwnerBaseComponent {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    CylHistoryDefect X.history.lower ⊕ ↥X.history.verticalDefects →
      AuxiliaryHistoryBaseComponent X :=
  fun d => (cylInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).connectedComponentMk
    (d.elim (cylInterfaceLowerBaseObject X.history.lower X.history.verticalDefects) Sum.inr)

/-- A cube differs from the common reference at some stage of the isolated base component. -/
def auxiliaryRestrictedStageChange {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (C : AuxiliaryHistoryBaseComponent X) (c : Cube) : Prop :=
  let keep := fun D => D = C
  let φ := auxiliaryReference S
  let L := X.history.lower
  let F := X.history.verticalDefects
  cylInterfaceRestrictedIntermediate L F keep c ≠ φ c ∨
    cylInterfaceRestrictedOutput L F keep c ≠ φ c ∨
    cylInterfaceRestrictedInterface X.history keep c ≠ φ c

/-- The union of the three deviations from the reference in an isolated
base component is exactly the set of cubes changed by its retained owners
at their respective inverse sorting steps (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem auxiliaryRestrictedStageChanges_iff_owner {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryHistoryBaseComponent X) (c : Cube) :
    let keep := fun D => D = C
    let φ := auxiliaryReference S
    let L := X.history.lower
    let F := X.history.verticalDefects
    let T := cylInterfaceRestrictedIntermediate L F keep
    let H := cylInterfaceRestrictedOutput L F keep
    let I := cylInterfaceRestrictedInterface X.history keep
    (T c ≠ φ c ∨ H c ≠ φ c ∨ I c ≠ φ c) ↔
      (∃ d : CylHistoryOuterDefect L,
        auxiliaryOwnerBaseComponent X (.inl (.inl d)) = C ∧ d.val.configuration c ≠ φ c) ∨
      (∃ d : CylHistoryInnerDefect L,
        auxiliaryOwnerBaseComponent X (.inl (.inr d)) = C ∧ d.val.configuration c ≠ L.intermediate c) ∨
      (∃ d : ↥F,
        auxiliaryOwnerBaseComponent X (.inr d) = C ∧ d.val.configuration c ≠ L.finalSurface c) := by
  intro keep φ L F T H I
  classical
  have ht : T c ≠ φ c ↔ ∃ d : CylHistoryOuterDefect L,
      auxiliaryOwnerBaseComponent X (.inl (.inl d)) = C ∧ d.val.configuration c ≠ φ c := by
    let G := cylInterfaceRetainedOuterDefects L F keep
    have hG : CylAxisDefectFamilySeparated G := cylInterfaceRetainedOuterDefects_separated L F keep
    constructor
    · intro hc
      obtain ⟨d, hd, hdc⟩ := cyl_patch_changed_spin_member G hG c hc
      obtain ⟨_, hd, hk⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨d, hd⟩, hk, hdc⟩
    · rintro ⟨d, hk, hc⟩
      exact cyl_patch_changed_spin_of_member G hG d.val
        (Finset.mem_filter.mpr ⟨d.property, d.property, hk⟩) c hc
  have hh : H c ≠ T c ↔ ∃ d : CylHistoryInnerDefect L,
      auxiliaryOwnerBaseComponent X (.inl (.inr d)) = C ∧ d.val.configuration c ≠ L.intermediate c := by
    change rebaseCylAxisDefectPatch _ _ T c ≠ T c ↔ _
    rw [rebase_ne_iff _ _ _ (fun d hd hc =>
      auxiliaryRestrictedInnerDefect_local X keep ⟨d, hd⟩ c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))]
    constructor
    · rintro ⟨d, hd, hc⟩
      obtain ⟨_, hd, hk⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨d, hd⟩, hk, hc⟩
    · rintro ⟨d, hk, hc⟩
      exact ⟨d.val, Finset.mem_filter.mpr ⟨d.property, d.property, hk⟩, hc⟩
  have hi : I c ≠ H c ↔ ∃ d : ↥F,
      auxiliaryOwnerBaseComponent X (.inr d) = C ∧ d.val.configuration c ≠ L.finalSurface c := by
    change rebaseCylAxisDefectPatch _ _ H c ≠ H c ↔ _
    have hlocal (d : CylAxisDefect (auxiliaryPeriodMap S) 2 L.finalSurface)
        (hd : d ∈ cylInterfaceRetainedVerticalDefects X.history keep)
        (hc : axisPlanePoint 2 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support) :
        H c = L.finalSurface c := by
      obtain ⟨_, hd, hk⟩ := Finset.mem_filter.mp hd
      have hc' : squareOfCube c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.support := hc
      have he := (auxiliaryRestrictedLower_neighborhood_eq X h₃ keep ⟨d, hd⟩ hk
        (squareOfCube c) (mem_nbhd2_of_sqStarDist_le hc' (by simp [sqStarDist_eq_supDist])) c.2.2).2
      simpa only [squareOfCube, Prod.eta] using he
    rw [rebase_ne_iff _ _ _ hlocal]
    constructor
    · rintro ⟨d, hd, hc⟩
      obtain ⟨_, hd, hk⟩ := Finset.mem_filter.mp hd
      exact ⟨⟨d, hd⟩, hk, hc⟩
    · rintro ⟨d, hk, hc⟩
      exact ⟨d.val, Finset.mem_filter.mpr ⟨d.property, d.property, hk⟩, hc⟩
  rw [← ht, ← hh, ← hi]
  cases φ c <;> cases T c <;> cases H c <;> cases I c <;> decide

end TiltedIsing.Impl.RG
