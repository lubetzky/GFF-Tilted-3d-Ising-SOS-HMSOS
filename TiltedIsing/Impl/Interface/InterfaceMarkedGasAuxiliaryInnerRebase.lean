-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryDefectRebase
import TiltedIsing.Impl.Interface.InterfacePerturbedCylAxisStage
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Retaining the inner-stage bubble tests

See the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. The rebased defect has two tests, one in the physical
vertical direction and one in the frame of its sorting direction.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3}
  {τ ρ : Cube → Bool}

/-- Rotating a single rebased defect to its sorting frame transports the
two-square first-exit test. -/
theorem cylSingleRebase_rotated_noBubble_of_neighborhood_eq
    (d : CylAxisDefect P i τ)
    (hd : PlaneNoBubble (axisRotatedConfig i d.configuration))
    (hρ : AntitoneIn i ρ) (hEnds : HasFiberEnds i ρ)
    (hLocal : ∀ c : Cube, axisPlanePoint i c ∈ nbhd2 (cylAxisSupportLift P i d.support) →
      ρ c = τ c) :
    PlaneNoBubble (axisRotatedConfig i (cylSingleRebase d ρ)) := by
  let a := cylRotDefect d hd
  have hEq : axisRotatedConfig i (cylSingleRebase d ρ) =
      cylSingleRebase a (axisRotatedConfig i ρ) := by
    funext c
    change cylSingleRebase d ρ (axisUnrotateCube i c) = _
    rw [cylSingleRebase_apply d, cylSingleRebase_apply a]
    simp only [axisPlanePoint_two_unrotate (i := i) c]
    rfl
  rw [hEq]
  have he := hasVerticalEnds_rot hEnds
  refine cylSingleRebase_vertical_noBubble (isGraphConfiguration_of_antitone2_ends
    (antitoneIn_two_rot hρ) he) he ?_
  intro c hc
  change ρ (axisUnrotateCube i c) = τ (axisUnrotateCube i c)
  apply hLocal
  rw [← axisPlanePoint_two_unrotate (i := i) c]
  exact hc

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylInterfaceRestrictedIntermediate H F keep

/-- The retained inner defect sees the original intermediate graph throughout its
two-square neighborhood. -/
theorem auxiliaryRestrictedInnerDefect_local
    (d : ↥(cylInterfaceRetainedInnerDefects H F keep)) (c : Cube)
    (hc : axisPlanePoint 1 c ∈ nbhd2 (cylAxisSupportLift Pₛ 1 d.val.support)) :
    (T) c = (H).intermediate c := by
  obtain ⟨hdH, _, hdKeep⟩ := Finset.mem_filter.mp d.2
  exact auxiliaryRestrictedIntermediate_innerNeighborhood_eq X keep ⟨d.val, hdH⟩ hdKeep c hc

/-- In an active third stage the rebased inner defects remain bubble-free in the
physical vertical frame. -/
theorem auxiliaryRestrictedInnerDefect_physical_noBubble
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (d : ↥(cylInterfaceRetainedInnerDefects H F keep)) :
    PlaneNoBubble (cylSingleRebase d.val T) := by
  have hT := auxiliaryRestrictedLower_orders X keep
  have hdH := (Finset.mem_filter.mp d.2).1
  have hAnti : AntitoneIn 2 (cylSingleRebase d.val T) := by
    unfold cylSingleRebase
    apply cylRebase_antitone_of_neighborhood_eq (H).innerSeparated _
      (Finset.singleton_subset_iff.mpr hdH) hT.2.1
    · rw [← (H).finalIsPatch]
      exact (H).finalSos
    · intro a ha c hc
      obtain rfl := Finset.mem_singleton.mp ha
      exact auxiliaryRestrictedInnerDefect_local X keep d c hc
  have hEnds := (auxiliaryRestrictedLower_verticalEnds X keep hS).1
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
def auxiliaryRestrictedInnerDefect
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (d : ↥(cylInterfaceRetainedInnerDefects H F keep)) : CylAxisDefect Pₛ 1 T :=
  cylRebasedDefect d.val (auxiliaryRestrictedLower_periodic X keep).1
    (tetris_eq_self_of_antitone 1 T (auxiliaryRestrictedIntermediate_innerEnds X keep h)
      (auxiliaryRestrictedLower_orders X keep).1)
    (fun c hc => auxiliaryRestrictedInnerDefect_local X keep d c
      (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (auxiliaryRestrictedInnerDefect_physical_noBubble X keep hS d)

/-- Rebasing the retained inner state also preserves its active sorting-frame end test. -/
theorem auxiliaryRestrictedInnerDefect_rotated_noBubble
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (d : ↥(cylInterfaceRetainedInnerDefects H F keep)) :
    PlaneNoBubble (axisRotatedConfig 1 (auxiliaryRestrictedInnerDefect X keep hS h d).configuration) := by
  change PlaneNoBubble (axisRotatedConfig 1 (cylSingleRebase d.val T))
  exact cylSingleRebase_rotated_noBubble_of_neighborhood_eq d.val
    ((X.innerStep.2 h).2.2 _ (Finset.mem_filter.mp d.2).1)
    (auxiliaryRestrictedLower_orders X keep).1 (auxiliaryRestrictedIntermediate_innerEnds X keep h)
    (auxiliaryRestrictedInnerDefect_local X keep d)

end
end TiltedIsing.Impl.Interface
