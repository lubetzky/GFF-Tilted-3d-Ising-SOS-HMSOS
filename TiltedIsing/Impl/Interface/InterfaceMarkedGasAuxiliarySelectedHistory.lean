-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerRebase
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Admissible deletion of actual auxiliary components

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. Restrict the lower history, rebase the
retained defects on the new references, and retain the active-fiber tests.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ ρ : Cube → Bool}
  {G : Finset (CylAxisDefect P i τ)}

/-- The same finite family of states after rebasing each of its selected members. -/
def cylRebasedFamily (G : Finset (CylAxisDefect P i τ))
    (f : ↥G → CylAxisDefect P i ρ) : Finset (CylAxisDefect P i ρ) :=
  G.attach.image f

theorem cylRebasedFamily_mem_iff (f : ↥G → CylAxisDefect P i ρ)
    (d : CylAxisDefect P i ρ) : d ∈ cylRebasedFamily G f ↔ ∃ a : ↥G, f a = d := by
  simp only [cylRebasedFamily, Finset.mem_image, Finset.mem_attach, true_and]

/-- Rebasing that preserves the actual quotient support preserves family separation. -/
theorem cylRebasedFamily_separated_of_support_eq (f : ↥G → CylAxisDefect P i ρ)
    (hs : ∀ d, (f d).support = d.val.support) (hG : CylAxisDefectFamilySeparated G) :
    CylAxisDefectFamilySeparated (cylRebasedFamily G f) := by
  intro a ha b hb hab x hx y hy
  obtain ⟨d, rfl⟩ := (cylRebasedFamily_mem_iff f a).mp ha
  obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f b).mp hb
  have hne : d.val ≠ e.val := fun h => hab (congrArg f (Subtype.ext h))
  exact hG _ d.2 _ e.2 hne x (hs d ▸ hx) y (hs e ▸ hy)

/-- Combining the individually rebased defect states reads the existing selected patch. -/
theorem cylRebasedFamily_patch_eq_of_support_eq (f : ↥G → CylAxisDefect P i ρ)
    (hs : ∀ d, (f d).support = d.val.support)
    (hc : ∀ d, (f d).configuration = cylSingleRebase d.val ρ)
    (hG : CylAxisDefectFamilySeparated G) :
    combineCylAxisDefectFamily P i ρ (cylRebasedFamily G f)
        (cylRebasedFamily_separated_of_support_eq f hs hG) =
      rebaseCylAxisDefectPatch G hG ρ := by
  funext c
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hcd⟩ := h
    let a : ↥G := ⟨d, hd⟩
    have ha := (cylRebasedFamily_mem_iff f (f a)).mpr ⟨a, rfl⟩
    rw [combineCylAxisDefectFamily_eq_on_support _ _ _ ha c (by rw [hs]; exact hcd),
      hc, cylSingleRebase_apply, ite_eq_left hcd,
      rebaseCylAxisDefectPatch, ite_eq_left ⟨d, hd, hcd⟩,
      combineCylAxisDefectFamily_eq_on_support G hG d hd c hcd]
  · rw [rebaseCylAxisDefectPatch, ite_eq_right h]
    apply combineCylAxisDefectFamily_eq_off_support
    intro d hd
    obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff f d).mp hd
    rw [hs]
    exact fun ha => h ⟨a.val, a.2, ha⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylInterfaceRestrictedIntermediate H F keep
local notation "R" => cylInterfaceRestrictedOutput H F keep
local notation "I" => cylInterfaceRestrictedInterface X.history keep
local notation "GO" => cylInterfaceRetainedOuterDefects H F keep
local notation "GI" => cylInterfaceRetainedInnerDefects H F keep
local notation "GV" => cylInterfaceRetainedVerticalDefects X.history keep
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- The retained inner family rebased on the retained intermediate graph, with
an empty family in the inactive direction. -/
def auxiliaryRestrictedInnerFamily : Finset (CylAxisDefect Pₛ 1 T) :=
  if h : N₁ ≠ 0 then cylRebasedFamily GI (auxiliaryRestrictedInnerDefect X keep hS h)
  else ∅

/-- The inner patch test is imposed only on an active direction. -/
theorem auxiliaryRestrictedInnerFamily_rotated_noBubble (h : N₁ ≠ 0)
    (d : CylAxisDefect Pₛ 1 T) (hd : d ∈ auxiliaryRestrictedInnerFamily X keep hS) :
    PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  rw [auxiliaryRestrictedInnerFamily, dite_eq_left h] at hd
  obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
  exact auxiliaryRestrictedInnerDefect_rotated_noBubble X keep hS h a

theorem auxiliaryRestrictedInnerFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryRestrictedInnerFamily X keep hS) := by
  unfold auxiliaryRestrictedInnerFamily
  split_ifs
  · exact cylRebasedFamily_separated_of_support_eq _ (fun _ => rfl)
      (cylInterfaceRetainedInnerDefects_separated H F keep)
  · intro d hd
    simp at hd

theorem auxiliaryRestrictedInnerFamily_nonempty (d : CylAxisDefect Pₛ 1 T)
    (hd : d ∈ auxiliaryRestrictedInnerFamily X keep hS) : d.support.Nonempty := by
  unfold auxiliaryRestrictedInnerFamily at hd
  split_ifs at hd
  · obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
    exact (H).innerSupportsNonempty a.val (Finset.mem_filter.mp a.2).1
  · simp at hd

theorem auxiliaryRestrictedInnerFamily_patch :
    (R) = combineCylAxisDefectFamily Pₛ 1 T (auxiliaryRestrictedInnerFamily X keep hS)
      (auxiliaryRestrictedInnerFamily_separated X keep hS) := by
  by_cases h : N₁ ≠ 0
  · let f := auxiliaryRestrictedInnerDefect X keep hS h
    have e : auxiliaryRestrictedInnerFamily X keep hS = cylRebasedFamily GI f :=
      dite_eq_left h
    have hsep := cylInterfaceRetainedInnerDefects_separated H F keep
    have hp := cylRebasedFamily_patch_eq_of_support_eq f (fun _ => rfl) (fun _ => rfl) hsep
    funext c
    exact (congrFun hp c).symm.trans
      (combineCylAxisDefectFamily_congr e (auxiliaryRestrictedInnerFamily_separated X keep hS)
        (cylRebasedFamily_separated_of_support_eq f (fun _ => rfl) hsep) c).symm
  · have e : auxiliaryRestrictedInnerFamily X keep hS = ∅ := dite_eq_right h
    have hs : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 1 T)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    rw [combineCylAxisDefectFamily_congr e (auxiliaryRestrictedInnerFamily_separated X keep hS) hs,
      combineCylAxisDefectFamily_empty]
    exact congrFun ((auxiliaryRestrictedOutput_sorting X keep).2 (not_ne_iff.mp h)) c

/-- The two lower stages produced by retaining actual auxiliary components. -/
def auxiliaryRestrictedTwoStepHistory :
    CylTwoStepHistory Pₛ (auxiliaryReference S) (auxiliaryReference_isMonotone S) where
  outerDefects := GO
  outerSupportsNonempty := fun d hd => (H).outerSupportsNonempty d (Finset.mem_filter.mp hd).1
  outerSeparated := cylInterfaceRetainedOuterDefects_separated H F keep
  intermediate := T
  intermediatePeriodic := ⟨(auxiliaryRestrictedLower_periodic X keep).1,
    (auxiliaryRestrictedLower_verticalEnds X keep hS).1⟩
  intermediateHmsos := auxiliaryRestrictedIntermediate_hmsos X keep hS
  intermediateIsPatch := rfl
  outerTetris := by
    by_cases h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0
    · exact Or.inl ((auxiliaryRestrictedIntermediate_sorting X keep).1 h)
    · exact Or.inr ((auxiliaryRestrictedIntermediate_sorting X keep).2 (not_ne_iff.mp h))
  innerDefects := auxiliaryRestrictedInnerFamily X keep hS
  innerSupportsNonempty := auxiliaryRestrictedInnerFamily_nonempty X keep hS
  innerSeparated := auxiliaryRestrictedInnerFamily_separated X keep hS
  finalSurface := R
  finalPeriodic := ⟨(auxiliaryRestrictedLower_periodic X keep).2,
    (auxiliaryRestrictedLower_verticalEnds X keep hS).2⟩
  finalSos := (auxiliaryRestrictedLower_orders X keep).2.2
  finalIsPatch := auxiliaryRestrictedInnerFamily_patch X keep hS
  innerTetris := by
    by_cases h : N₁ ≠ 0
    · exact Or.inl ((auxiliaryRestrictedOutput_sorting X keep).1 h)
    · exact Or.inr ((auxiliaryRestrictedOutput_sorting X keep).2 (not_ne_iff.mp h))

/-- Every selection of base components from an active auxiliary history is an
admissible history on the same matching cylinder. -/
def auxiliaryRestrictedHistory : AuxiliaryInterfaceHistory S where
  history :=
    { lower := auxiliaryRestrictedTwoStepHistory X keep hS
      verticalDefects := cylRebasedFamily GV (auxiliaryRestrictedVerticalDefect X keep hS)
      verticalNonempty := by
        intro d hd
        obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
        exact X.history.verticalNonempty a.val (Finset.mem_filter.mp a.2).1
      verticalSeparated := cylRebasedFamily_separated_of_support_eq _ (fun _ => rfl)
        (cylInterfaceRetainedVerticalDefects_separated X.history keep)
      interface := I
      interfaceAdmissible := ⟨auxiliaryRestrictedInterface_periodic X keep,
        auxiliaryRestrictedInterface_planeNoBubble hS X keep⟩
      interfaceIsPatch := (cylRebasedFamily_patch_eq_of_support_eq
        (auxiliaryRestrictedVerticalDefect X keep hS) (fun _ => rfl) (fun _ => rfl)
        (cylInterfaceRetainedVerticalDefects_separated X.history keep)).symm
      verticalTetris := auxiliaryRestrictedInterface_verticalTetris X keep hS }
  outerStep := ⟨(auxiliaryRestrictedIntermediate_sorting X keep).2, fun h =>
    ⟨(auxiliaryRestrictedIntermediate_sorting X keep).1 h, fun d hd =>
      (X.outerStep.2 h).2 d (Finset.mem_filter.mp hd).1⟩⟩
  innerStep := ⟨(auxiliaryRestrictedOutput_sorting X keep).2, fun h =>
    ⟨(auxiliaryRestrictedOutput_sorting X keep).1 h, auxiliaryRestrictedIntermediate_innerEnds X keep h,
      auxiliaryRestrictedInnerFamily_rotated_noBubble X keep hS h⟩⟩
  verticalIdentityOfInactive := fun h => (hS.ne' h).elim

end
end TiltedIsing.Impl.Interface
