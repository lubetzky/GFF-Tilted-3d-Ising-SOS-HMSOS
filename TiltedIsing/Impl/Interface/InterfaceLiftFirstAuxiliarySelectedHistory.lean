-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryInnerNeighborhood
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryVerticalNeighborhood
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.IsolatedStageEnergy
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicOuterBox

/-! # Restricting a lift-first auxiliary history to whole base components

The reconstructed history satisfies the same sorting and end tests on its
cylinder (the proof of Lemma 3.24 [`lem:interface-components`]; Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`] ).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

section Sorting

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "ref" => auxiliaryReference S
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep
local notation "R" => cylLiftFirstInterfaceRestrictedOutput H F keep

/-- The retained outer defects of the actual auxiliary history still sort to the
matching reference. In the inactive branch the restriction is the identity. -/
theorem auxiliaryLiftFirstRestrictedIntermediate_sorting :
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 → tetris 0 T = ref) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0 → T = ref) := by
  constructor
  · intro h
    rw [cylLiftFirstInterfaceRestrictedIntermediate, ← auxiliaryRebase_sameReference]
    exact cylRebase_tetris_of_support_eq _ (auxiliaryReference_tetris_self S 0 h) (fun _ _ _ _ => rfl)
  · intro h
    have he := (auxiliaryHistory_inactiveDefects X).1 h
    funext c
    unfold cylLiftFirstInterfaceRestrictedIntermediate
    apply combineCylAxisDefectFamily_eq_off_support
    intro d hd
    have hd' := (Finset.mem_filter.mp hd).1
    simpa [he] using hd'

/-- The retained lower stages preserve the transverse monotonicity used in the
HMSOS and SOS graph tests. -/
theorem auxiliaryLiftFirstRestrictedLower_orders :
    AntitoneIn 1 T ∧ AntitoneIn 2 T ∧ AntitoneIn 2 R := by
  have houter (j : Fin 3) (href : AntitoneIn j ref) (hH : AntitoneIn j (H).intermediate) :
      AntitoneIn j T := by
    rw [cylLiftFirstInterfaceRestrictedIntermediate, ← auxiliaryRebase_sameReference]
    apply cylRebase_antitone_of_neighborhood_eq (H).outerSeparated _ (Finset.filter_subset _ _) href
    · rw [← (H).intermediateIsPatch]
      exact hH
    · exact fun _ _ _ _ => rfl
  have ht₁ := houter 1 (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 1)
    (antitoneIn1_of_hmsosSurface (H).intermediateHmsos)
  have ht₂ := houter 2 (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 2)
    (planarHistory_hmsos_orders _ (H).intermediateHmsos).2
  refine ⟨ht₁, ht₂, ?_⟩
  apply cylRebase_antitone_of_neighborhood_eq (H).innerSeparated _ (Finset.filter_subset _ _) ht₂
  · rw [← (H).finalIsPatch]
    exact (H).finalSos
  · intro d hd
    obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d, hdH⟩ hdKeep

end Sorting

section Pointwise

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
  {τ τ' : Cube → Bool}

private theorem cylRebase_pointwise_choice
    {F G : Finset (CylAxisDefect P i τ)} (hF : CylAxisDefectFamilySeparated F)
    (hG : CylAxisDefectFamilySeparated G) (hGF : G ⊆ F) (c : Cube) :
    rebaseCylAxisDefectPatch G hG τ' c = τ' c ∨
      rebaseCylAxisDefectPatch G hG τ' c = combineCylAxisDefectFamily P i τ F hF c := by
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · right
    rw [rebaseCylAxisDefectPatch, ite_eq_left h]
    obtain ⟨d, hd, hc⟩ := h
    rw [combineCylAxisDefectFamily_eq_on_support G hG d hd c hc,
      combineCylAxisDefectFamily_eq_on_support F hF d (hGF hd) c hc]
  · exact Or.inl (ite_eq_right h)

end Pointwise

section Ends

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "ref" => auxiliaryReference S
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep
local notation "R" => cylLiftFirstInterfaceRestrictedOutput H F keep

private theorem auxiliaryLiftFirstRestrictedIntermediate_choice (c : Cube) :
    (T) c = ref c ∨ (T) c = (H).intermediate c := by
  unfold cylLiftFirstInterfaceRestrictedIntermediate
  rw [(H).intermediateIsPatch]
  by_cases h : ∃ d ∈ cylLiftFirstInterfaceRetainedOuterDefects H F keep,
      axisPlanePoint 0 c ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.support
  · obtain ⟨d, hd, hc⟩ := h
    have hFull := (Finset.mem_filter.mp hd).1
    right
    rw [combineCylAxisDefectFamily_eq_on_support _ _ d hd c hc,
      combineCylAxisDefectFamily_eq_on_support _ _ d hFull c hc]
  · exact Or.inl (combineCylAxisDefectFamily_eq_off_support _ _ c
      (fun d hd hc => h ⟨d, hd, hc⟩))

/-- The selected intermediate surface retains the actual second-axis ends whenever
the second inverse step is active. -/
theorem auxiliaryLiftFirstRestrictedIntermediate_innerEnds
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0) :
    HasFiberEnds 1 T :=
  hasFiberEnds_of_two_choices (auxiliaryReference_hasFiberEnds S 1 h) (X.innerStep.2 h).2.1
    (auxiliaryLiftFirstRestrictedIntermediate_choice X keep)

/-- Both selected lower configurations retain their vertical fiber ends in an active sector. -/
theorem auxiliaryLiftFirstRestrictedLower_verticalEnds
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    HasVerticalEnds T ∧ HasVerticalEnds R := by
  have hT := hasFiberEnds_of_two_choices (auxiliaryReference_hasFiberEnds S 2 h.ne')
    (hasFiberEndsTwo_iff.mpr (H).intermediatePeriodic.2) (auxiliaryLiftFirstRestrictedIntermediate_choice X keep)
  refine ⟨hasFiberEndsTwo_iff.mp hT, hasFiberEndsTwo_iff.mp ?_⟩
  apply hasFiberEnds_of_two_choices hT (hasFiberEndsTwo_iff.mpr (H).finalPeriodic.2)
  intro c
  unfold cylLiftFirstInterfaceRestrictedOutput
  rw [(H).finalIsPatch]
  exact cylRebase_pointwise_choice (H).innerSeparated _ (Finset.filter_subset _ _) c

/-- The selected intermediate configuration satisfies the actual HMSOS test. -/
theorem auxiliaryLiftFirstRestrictedIntermediate_hmsos
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    IsHMSOSSurface T := by
  obtain ⟨h₁, h₂, _⟩ := auxiliaryLiftFirstRestrictedLower_orders X keep
  have he := (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep h).1
  exact ⟨isGraphConfiguration_of_antitone2_ends h₂ he,
    columnHeight_antitone_x2 _ (hasFiberEndsTwo_iff.mpr he) h₁⟩

/-- The second inverse step of the restricted lower configurations satisfies the
active sorting equation and the inactive identity equation. -/
theorem auxiliaryLiftFirstRestrictedOutput_sorting :
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 → tetris 1 R = T) ∧
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0 → R = T) := by
  constructor
  · intro h
    apply cylRebase_tetris_of_support_eq
    · exact tetris_eq_self_of_antitone 1 T (auxiliaryLiftFirstRestrictedIntermediate_innerEnds X keep h)
        (auxiliaryLiftFirstRestrictedLower_orders X keep).1
    · intro d hd c hc
      obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp hd
      exact auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d, hdH⟩ hdKeep c
        (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  · intro h
    have he := (auxiliaryHistory_inactiveDefects X).2 h
    funext c
    unfold cylLiftFirstInterfaceRestrictedOutput
    rw [rebaseCylAxisDefectPatch, ite_eq_right]
    rintro ⟨d, hd, _⟩
    have hd' := (Finset.mem_filter.mp hd).1
    simpa [he] using hd'

/-- The selected interface sorts along the vertical fibers to the selected lower
output on the actual active cylinder. -/
theorem auxiliaryLiftFirstRestrictedInterface_verticalTetris
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    tetris 2 (cylLiftFirstInterfaceRestrictedInterface X.history keep) = R := by
  apply cylRebase_tetris_of_support_eq
  · exact tetris_eq_self_of_antitone 2 R
      (hasFiberEndsTwo_iff.mpr (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep h).2)
      (auxiliaryLiftFirstRestrictedLower_orders X keep).2.2
  · intro d hd c hc
    obtain ⟨hdF, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact (auxiliaryLiftFirstRestrictedLower_neighborhood_eq X h keep ⟨d, hdF⟩ hdKeep
      (axisPlanePoint 2 c) (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
      c.2.2).2

end Ends

section VerticalRebase

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep
local notation "R" => cylLiftFirstInterfaceRestrictedOutput H F keep

/-- The recomputed lower stages are periodic on the actual matching cylinder. -/
theorem auxiliaryLiftFirstRestrictedLower_periodic :
    CylPeriodic Pₛ T ∧ CylPeriodic Pₛ R := by
  have ht : CylPeriodic Pₛ T := by
    have h := cylRebase_periodic_of_periodic (cylLiftFirstInterfaceRetainedOuterDefects H F keep)
      (cylLiftFirstInterfaceRetainedOuterDefects_separated H F keep) (auxiliaryReference_periodic S)
    intro t c
    have he (a : Cube) :
        rebaseCylAxisDefectPatch (cylLiftFirstInterfaceRetainedOuterDefects H F keep)
          (cylLiftFirstInterfaceRetainedOuterDefects_separated H F keep) (auxiliaryReference S) a = (T) a := by
      by_cases hs : ∃ d ∈ cylLiftFirstInterfaceRetainedOuterDefects H F keep,
          axisPlanePoint 0 a ∈ cylAxisSupportLift Pₛ 0 d.support
      · exact ite_eq_left hs
      · rw [rebaseCylAxisDefectPatch, ite_eq_right hs, cylLiftFirstInterfaceRestrictedIntermediate]
        exact (combineCylAxisDefectFamily_eq_off_support _ _ _ (fun d hd hc => hs ⟨d, hd, hc⟩)).symm
    rw [← he, ← he]
    exact h t c
  exact ⟨ht, cylRebase_periodic_of_periodic _ _ ht⟩

/-- A retained vertical state is a genuine defect over the restricted lower
output of the actual auxiliary history. -/
def auxiliaryLiftFirstRestrictedVerticalDefect
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (d : ↥(cylLiftFirstInterfaceRetainedVerticalDefects X.history keep)) :
    CylAxisDefect Pₛ 2 R := by
  have hdF := (Finset.mem_filter.mp d.2).1
  have hdKeep := (Finset.mem_filter.mp d.2).2.2
  have hLocal (c : Cube) (hc : axisPlanePoint 2 c ∈
        nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
      (R) c = (H).finalSurface c :=
    (auxiliaryLiftFirstRestrictedLower_neighborhood_eq X hS keep ⟨d.val, hdF⟩ hdKeep
      (squareOfCube c) hc c.2.2).2
  have hAnti := (auxiliaryLiftFirstRestrictedLower_orders X keep).2.2
  have hEnds := (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).2
  have hFiber : HasFiberEnds 2 R := fun c => hEnds (squareOfCube c)
  exact cylRebasedDefect d.1 (auxiliaryLiftFirstRestrictedLower_periodic X keep).2 (tetris_eq_self_of_antitone 2 R hFiber hAnti)
    (fun c hc => hLocal c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (cylSingleRebase_vertical_noBubble (isGraphConfiguration_of_antitone2_ends hAnti hEnds)
      hEnds hLocal)

/-- The recomputed interface is periodic on the history's cylinder. -/
theorem auxiliaryLiftFirstRestrictedInterface_periodic :
    CylPeriodic (auxiliaryPeriodMap S) (cylLiftFirstInterfaceRestrictedInterface X.history keep) :=
  cylRebase_periodic_of_periodic _ _ (auxiliaryLiftFirstRestrictedLower_periodic X keep).2

/-- The recomputed interface has the required vertical spin ends. -/
theorem auxiliaryLiftFirstRestrictedInterface_verticalEnds
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    HasVerticalEnds (cylLiftFirstInterfaceRestrictedInterface X.history keep) := by
  apply hasFiberEndsTwo_iff.mp
  apply hasFiberEnds_of_two_choices
    (hasFiberEndsTwo_iff.mpr (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).2)
    (hasFiberEndsTwo_iff.mpr X.history.interfaceAdmissible.2.1)
  intro c
  unfold cylLiftFirstInterfaceRestrictedInterface
  rw [X.history.interfaceIsPatch]
  exact cylRebase_pointwise_choice X.history.verticalSeparated _
    (Finset.filter_subset _ _) c

end VerticalRebase

section FirstExit

/-- Every restriction of an actual active auxiliary history passes the vertical
plane no-bubble test on its own matching cylinder. -/
theorem auxiliaryLiftFirstRestrictedInterface_planeNoBubble {S : InterfaceMatchingSector}
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryLiftFirstBaseComponent X → Prop) :
    PlaneNoBubble (cylLiftFirstInterfaceRestrictedInterface X.history keep) := by
  apply cylVerticalRebase_planeNoBubble
  · exact isGraphConfiguration_of_antitone2_ends (auxiliaryLiftFirstRestrictedLower_orders X keep).2.2
      (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).2
  · exact auxiliaryLiftFirstRestrictedInterface_verticalEnds X keep hS
  · intro d hd c hc
    obtain ⟨hdF, _, hdKeep⟩ := Finset.mem_filter.mp hd
    exact (auxiliaryLiftFirstRestrictedLower_neighborhood_eq X hS keep ⟨d, hdF⟩ hdKeep
      (squareOfCube c) hc c.2.2).2

end FirstExit

section InnerRebase

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep

/-- The retained inner defect sees the original intermediate graph throughout its
two-square neighborhood. -/
theorem auxiliaryLiftFirstRestrictedInnerDefect_local
    (d : ↥(cylLiftFirstInterfaceRetainedInnerDefects H F keep)) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    (T) c = (H).intermediate c := by
  obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp d.2
  exact auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d.val, hdH⟩ hdKeep c hc

/-- In an active third stage the rebased inner defects remain bubble-free in the
physical vertical frame. -/
theorem auxiliaryLiftFirstRestrictedInnerDefect_physical_noBubble
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (d : ↥(cylLiftFirstInterfaceRetainedInnerDefects H F keep)) :
    PlaneNoBubble (cylSingleRebase d.val T) := by
  have hT := auxiliaryLiftFirstRestrictedLower_orders X keep
  have hdH := (Finset.mem_filter.mp d.2).1
  have hAnti : AntitoneIn 2 (cylSingleRebase d.val T) := by
    unfold cylSingleRebase
    apply cylRebase_antitone_of_neighborhood_eq (H).innerSeparated _
      (Finset.singleton_subset_iff.mpr hdH) hT.2.1
    · rw [← (H).finalIsPatch]
      exact (H).finalSos
    · intro a ha c hc
      obtain rfl := Finset.mem_singleton.mp ha
      exact auxiliaryLiftFirstRestrictedInnerDefect_local X keep d c hc
  have hEnds := (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).1
  have hBase : HasFiberEnds 2 T := hasFiberEndsTwo_iff.mpr hEnds
  have hOld : HasFiberEnds 2 d.val.configuration := hasFiberEndsTwo_iff.mpr
    d.val.periodicBubbleFree.2.1
  have he : HasFiberEnds 2 (cylSingleRebase d.val T) := by
    apply hasFiberEnds_of_two_choices hBase hOld
    intro c
    rw [cylSingleRebase_apply]
    split_ifs <;> simp
  exact planeNoBubble_of_antitone2_ends hAnti (hasFiberEndsTwo_iff.mp he)

/-- The selected inner states of an actual auxiliary history, with their new reference. -/
def auxiliaryLiftFirstRestrictedInnerDefect
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (d : ↥(cylLiftFirstInterfaceRetainedInnerDefects H F keep)) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryLiftFirstRestrictedLower_periodic X keep).1
    (tetris_eq_self_of_antitone 1 T (auxiliaryLiftFirstRestrictedIntermediate_innerEnds X keep h)
      (auxiliaryLiftFirstRestrictedLower_orders X keep).1)
    (fun c hc => auxiliaryLiftFirstRestrictedInnerDefect_local X keep d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (auxiliaryLiftFirstRestrictedInnerDefect_physical_noBubble X keep hS d)

/-- Rebasing the retained inner state also preserves its active sorting-frame end test. -/
theorem auxiliaryLiftFirstRestrictedInnerDefect_rotated_noBubble
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (d : ↥(cylLiftFirstInterfaceRetainedInnerDefects H F keep)) :
    PlaneNoBubble (axisRotatedConfig 1 (auxiliaryLiftFirstRestrictedInnerDefect X keep hS h d).configuration) := by
  change PlaneNoBubble (axisRotatedConfig 1 (cylSingleRebase d.val T))
  exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq d.val
    ((X.innerStep.2 h).2.2 _ (Finset.mem_filter.mp d.2).1)
    (auxiliaryLiftFirstRestrictedLower_orders X keep).1 (auxiliaryLiftFirstRestrictedIntermediate_innerEnds X keep h)
    (auxiliaryLiftFirstRestrictedInnerDefect_local X keep d)

end InnerRebase

section SelectedHistory

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylLiftFirstInterfaceRestrictedIntermediate H F keep
local notation "R" => cylLiftFirstInterfaceRestrictedOutput H F keep
local notation "I" => cylLiftFirstInterfaceRestrictedInterface X.history keep
local notation "GO" => cylLiftFirstInterfaceRetainedOuterDefects H F keep
local notation "GI" => cylLiftFirstInterfaceRetainedInnerDefects H F keep
local notation "GV" => cylLiftFirstInterfaceRetainedVerticalDefects X.history keep
local notation "N₁" => lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1

/-- The retained inner family rebased on the retained intermediate graph, with
an empty family in the inactive direction. -/
def auxiliaryLiftFirstRestrictedInnerFamily : Finset (CylAxisDefect Pₛ 1 T) :=
  if h : N₁ ≠ 0 then cylRebasedFamily GI (auxiliaryLiftFirstRestrictedInnerDefect X keep hS h)
  else ∅

/-- The inner patch test is imposed only on an active direction. -/
theorem auxiliaryLiftFirstRestrictedInnerFamily_rotated_noBubble (h : N₁ ≠ 0)
    (d : CylAxisDefect Pₛ 1 T) (hd : d ∈ auxiliaryLiftFirstRestrictedInnerFamily X keep hS) :
    PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  rw [auxiliaryLiftFirstRestrictedInnerFamily, dite_eq_left h] at hd
  obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
  exact auxiliaryLiftFirstRestrictedInnerDefect_rotated_noBubble X keep hS h a

theorem auxiliaryLiftFirstRestrictedInnerFamily_separated :
    CylAxisDefectFamilySeparated (auxiliaryLiftFirstRestrictedInnerFamily X keep hS) := by
  unfold auxiliaryLiftFirstRestrictedInnerFamily
  split_ifs
  · exact cylRebasedFamily_separated_of_support_eq _ (fun _ => rfl)
      (cylLiftFirstInterfaceRetainedInnerDefects_separated H F keep)
  · intro d hd
    simp at hd

theorem auxiliaryLiftFirstRestrictedInnerFamily_nonempty (d : CylAxisDefect Pₛ 1 T)
    (hd : d ∈ auxiliaryLiftFirstRestrictedInnerFamily X keep hS) : d.support.Nonempty := by
  unfold auxiliaryLiftFirstRestrictedInnerFamily at hd
  split_ifs at hd
  · obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
    exact (H).innerSupportsNonempty a.val (Finset.mem_filter.mp a.2).1
  · simp at hd

theorem auxiliaryLiftFirstRestrictedInnerFamily_patch :
    (R) = combineCylAxisDefectFamily Pₛ 1 T (auxiliaryLiftFirstRestrictedInnerFamily X keep hS)
      (auxiliaryLiftFirstRestrictedInnerFamily_separated X keep hS) := by
  by_cases h : N₁ ≠ 0
  · let f := auxiliaryLiftFirstRestrictedInnerDefect X keep hS h
    have e : auxiliaryLiftFirstRestrictedInnerFamily X keep hS = cylRebasedFamily GI f :=
      dite_eq_left h
    have hsep := cylLiftFirstInterfaceRetainedInnerDefects_separated H F keep
    have hp := cylRebasedFamily_patch_eq_of_support_eq f (fun _ => rfl) (fun _ => rfl) hsep
    funext c
    exact (congrFun hp c).symm.trans
      (combineCylAxisDefectFamily_congr e (auxiliaryLiftFirstRestrictedInnerFamily_separated X keep hS)
        (cylRebasedFamily_separated_of_support_eq f (fun _ => rfl) hsep) c).symm
  · have e : auxiliaryLiftFirstRestrictedInnerFamily X keep hS = ∅ := dite_eq_right h
    have hs : CylAxisDefectFamilySeparated (∅ : Finset (CylAxisDefect Pₛ 1 T)) :=
      fun d hd => (Finset.notMem_empty d hd).elim
    funext c
    rw [combineCylAxisDefectFamily_congr e (auxiliaryLiftFirstRestrictedInnerFamily_separated X keep hS) hs,
      combineCylAxisDefectFamily_empty]
    exact congrFun ((auxiliaryLiftFirstRestrictedOutput_sorting X keep).2 (not_ne_iff.mp h)) c

/-- The two lower stages produced by retaining actual auxiliary components. -/
def auxiliaryLiftFirstRestrictedTwoStepHistory :
    CylTwoStepHistory Pₛ (auxiliaryReference S) (auxiliaryReference_isMonotone S) where
  outerDefects := GO
  outerSupportsNonempty := fun d hd => (H).outerSupportsNonempty d (Finset.mem_filter.mp hd).1
  outerSeparated := cylLiftFirstInterfaceRetainedOuterDefects_separated H F keep
  intermediate := T
  intermediatePeriodic := ⟨(auxiliaryLiftFirstRestrictedLower_periodic X keep).1,
    (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).1⟩
  intermediateHmsos := auxiliaryLiftFirstRestrictedIntermediate_hmsos X keep hS
  intermediateIsPatch := rfl
  outerTetris := by
    by_cases h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0
    · exact Or.inl ((auxiliaryLiftFirstRestrictedIntermediate_sorting X keep).1 h)
    · exact Or.inr ((auxiliaryLiftFirstRestrictedIntermediate_sorting X keep).2 (not_ne_iff.mp h))
  innerDefects := auxiliaryLiftFirstRestrictedInnerFamily X keep hS
  innerSupportsNonempty := auxiliaryLiftFirstRestrictedInnerFamily_nonempty X keep hS
  innerSeparated := auxiliaryLiftFirstRestrictedInnerFamily_separated X keep hS
  finalSurface := R
  finalPeriodic := ⟨(auxiliaryLiftFirstRestrictedLower_periodic X keep).2,
    (auxiliaryLiftFirstRestrictedLower_verticalEnds X keep hS).2⟩
  finalSos := (auxiliaryLiftFirstRestrictedLower_orders X keep).2.2
  finalIsPatch := auxiliaryLiftFirstRestrictedInnerFamily_patch X keep hS
  innerTetris := by
    by_cases h : N₁ ≠ 0
    · exact Or.inl ((auxiliaryLiftFirstRestrictedOutput_sorting X keep).1 h)
    · exact Or.inr ((auxiliaryLiftFirstRestrictedOutput_sorting X keep).2 (not_ne_iff.mp h))

/-- Every selection of base components from an active auxiliary history is an
admissible history on the same matching cylinder. -/
def auxiliaryLiftFirstRestrictedHistory : AuxiliaryInterfaceHistory S where
  history :=
    { lower := auxiliaryLiftFirstRestrictedTwoStepHistory X keep hS
      verticalDefects := cylRebasedFamily GV (auxiliaryLiftFirstRestrictedVerticalDefect X keep hS)
      verticalNonempty := by
        intro d hd
        obtain ⟨a, rfl⟩ := (cylRebasedFamily_mem_iff _ _).mp hd
        exact X.history.verticalNonempty a.val (Finset.mem_filter.mp a.2).1
      verticalSeparated := cylRebasedFamily_separated_of_support_eq _ (fun _ => rfl)
        (cylLiftFirstInterfaceRetainedVerticalDefects_separated X.history keep)
      interface := I
      interfaceAdmissible := ⟨auxiliaryLiftFirstRestrictedInterface_periodic X keep,
        auxiliaryLiftFirstRestrictedInterface_planeNoBubble hS X keep⟩
      interfaceIsPatch := (cylRebasedFamily_patch_eq_of_support_eq
        (auxiliaryLiftFirstRestrictedVerticalDefect X keep hS) (fun _ => rfl) (fun _ => rfl)
        (cylLiftFirstInterfaceRetainedVerticalDefects_separated X.history keep)).symm
      verticalTetris := auxiliaryLiftFirstRestrictedInterface_verticalTetris X keep hS }
  outerStep := ⟨(auxiliaryLiftFirstRestrictedIntermediate_sorting X keep).2, fun h =>
    ⟨(auxiliaryLiftFirstRestrictedIntermediate_sorting X keep).1 h, fun d hd =>
      (X.outerStep.2 h).2 d (Finset.mem_filter.mp hd).1⟩⟩
  innerStep := ⟨(auxiliaryLiftFirstRestrictedOutput_sorting X keep).2, fun h =>
    ⟨(auxiliaryLiftFirstRestrictedOutput_sorting X keep).1 h, auxiliaryLiftFirstRestrictedIntermediate_innerEnds X keep h,
      auxiliaryLiftFirstRestrictedInnerFamily_rotated_noBubble X keep hS h⟩⟩
  verticalIdentityOfInactive := fun h => (hS.ne' h).elim

end SelectedHistory

end
end TiltedIsing.Impl.Interface
