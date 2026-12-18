-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryFirstExit
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # Rebasing selected auxiliary defects as cylinder states -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ ρ : Cube → Bool}

theorem cylSingletonSeparated (d : CylAxisDefect P i τ) :
    CylAxisDefectFamilySeparated ({d} : Finset _) := by
  intro a ha b hb hab
  exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim

/-- A single defect's configuration on its full supported cylinders, and the new
reference on all other columns. -/
def cylSingleRebase (d : CylAxisDefect P i τ) (ρ : Cube → Bool) : Cube → Bool :=
  rebaseCylAxisDefectPatch {d} (cylSingletonSeparated d) ρ

theorem cylSingleRebase_apply (d : CylAxisDefect P i τ) (c : Cube) :
    cylSingleRebase d ρ c =
      if axisPlanePoint i c ∈ cylAxisSupportLift P i d.support then d.configuration c else ρ c := by
  by_cases h : axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · rw [cylSingleRebase, rebaseCylAxisDefectPatch, ite_eq_left ⟨d, by simp, h⟩, ite_eq_left h]
    exact combineCylAxisDefectFamily_eq_on_support _ _ d (by simp) _ h
  · have hn : ¬ ∃ e ∈ ({d} : Finset _), axisPlanePoint i c ∈ cylAxisSupportLift P i e.support := by
      simp [h]
    rw [cylSingleRebase, rebaseCylAxisDefectPatch, ite_eq_right hn, ite_eq_right h]

theorem cylRebase_periodic_of_periodic
    (G : Finset (CylAxisDefect P i τ)) (hG : CylAxisDefectFamilySeparated G)
    (hρ : CylPeriodic P ρ) :
    CylPeriodic P (rebaseCylAxisDefectPatch G hG ρ) := by
  intro t c
  have hq : (QuotientAddGroup.mk (axisPlanePoint i (c + P t)) : CylAxisSquareTorus P i) =
      QuotientAddGroup.mk (axisPlanePoint i c) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change axisProjection i (c + P t) - axisProjection i c ∈ ((axisProjection i).comp P).range
    rw [map_add, add_sub_cancel_left]
    exact ⟨t, rfl⟩
  have he (d : CylAxisDefect P i τ) :
      axisPlanePoint i (c + P t) ∈ cylAxisSupportLift P i d.support ↔
      axisPlanePoint i c ∈ cylAxisSupportLift P i d.support := by
    change QuotientAddGroup.mk _ ∈ d.support ↔ QuotientAddGroup.mk _ ∈ d.support
    rw [hq]
  by_cases h : ∃ d ∈ G, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hc⟩ := h
    have hc' := (he d).mpr hc
    simp only [rebaseCylAxisDefectPatch]
    rw [ite_eq_left ⟨d, hd, hc'⟩, ite_eq_left ⟨d, hd, hc⟩,
      combineCylAxisDefectFamily_eq_on_support G hG d hd _ hc',
      combineCylAxisDefectFamily_eq_on_support G hG d hd _ hc, d.periodicBubbleFree.1 t c]
  · have hn : ¬ ∃ d ∈ G, axisPlanePoint i (c + P t) ∈ cylAxisSupportLift P i d.support :=
      fun ⟨d, hd, hc⟩ => h ⟨d, hd, (he d).mp hc⟩
    simp only [rebaseCylAxisDefectPatch, ite_eq_right hn, ite_eq_right h]
    exact hρ t c

theorem cylSingleRebase_support (d : CylAxisDefect P i τ)
    (hlocal : ∀ c, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support → ρ c = τ c) :
    axisDefectSupport i (cylSingleRebase d ρ) ρ = cylAxisSupportLift P i d.support := by
  rw [← d.supportLiftEq]
  simp only [axisDefectSupport_eq_changedCube_image]
  congr 1
  ext c
  change cylSingleRebase d ρ c ≠ ρ c ↔ d.configuration c ≠ τ c
  rw [cylSingleRebase_apply]
  split_ifs with hc
  · rw [hlocal c hc]
  · simp [cylDefect_eq_off_support d c hc]

/-- View a rebased support as a cylinder defect once its no-bubble and local
reference tests have been verified. -/
def cylRebasedDefect (d : CylAxisDefect P i τ)
    (hρ : CylPeriodic P ρ) (hSort : tetris i ρ = ρ)
    (hLocal : ∀ c, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support → ρ c = τ c)
    (hBubble : PlaneNoBubble (cylSingleRebase d ρ)) :
    CylAxisDefect P i ρ where
  configuration := cylSingleRebase d ρ
  support := d.support
  periodicBubbleFree := ⟨cylRebase_periodic_of_periodic _ _ hρ, hBubble⟩
  tetrisImage := cylRebase_tetris_of_support_eq (cylSingletonSeparated d) hSort (by
    intro a ha c hc
    obtain rfl := Finset.mem_singleton.mp ha
    exact hLocal c hc)
  supportLiftEq := cylSingleRebase_support d hLocal
  connected := d.connected

theorem cylSingleRebase_verticalEnds {d : CylAxisDefect P 2 τ}
    (hρ : HasVerticalEnds ρ) :
    HasVerticalEnds (cylSingleRebase d ρ) := by
  intro x
  have hplane (z : ℤ) : axisPlanePoint 2 (x.1, x.2, z) = x := rfl
  have hf (z : ℤ) : column (cylSingleRebase d ρ) x z =
      if x ∈ cylAxisSupportLift P 2 d.support then column d.configuration x z else column ρ x z := by
    change cylSingleRebase d ρ (x.1, x.2, z) = _
    rw [cylSingleRebase_apply, hplane]
    rfl
  by_cases hx : x ∈ cylAxisSupportLift P 2 d.support
  · have he : column (cylSingleRebase d ρ) x = column d.configuration x := by
      funext z
      rw [hf, ite_eq_left hx]
    rw [he]
    exact d.periodicBubbleFree.2.1 x
  · have he : column (cylSingleRebase d ρ) x = column ρ x := by
      funext z
      rw [hf, ite_eq_right hx]
    rw [he]
    exact hρ x

theorem cylSingleRebase_vertical_noBubble {d : CylAxisDefect P 2 τ}
    (hρ : IsGraphConfiguration ρ) (hEnds : HasVerticalEnds ρ)
    (hLocal : ∀ c, squareOfCube c ∈ nbhd2 (cylAxisSupportLift P 2 d.support) → ρ c = τ c) :
    PlaneNoBubble (cylSingleRebase d ρ) := by
  apply cylVerticalRebase_planeNoBubble {d} (cylSingletonSeparated d) hρ
    (cylSingleRebase_verticalEnds hEnds)
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact hLocal

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (keep : AuxiliaryHistoryBaseComponent X → Prop)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "T" => cylInterfaceRestrictedIntermediate H F keep
local notation "R" => cylInterfaceRestrictedOutput H F keep

/-- The recomputed lower stages are periodic on the actual matching cylinder. -/
theorem auxiliaryRestrictedLower_periodic :
    CylPeriodic Pₛ T ∧ CylPeriodic Pₛ R := by
  have ht : CylPeriodic Pₛ T := by
    have h := cylRebase_periodic_of_periodic (cylInterfaceRetainedOuterDefects H F keep)
      (cylInterfaceRetainedOuterDefects_separated H F keep) (auxiliaryReference_periodic S)
    intro t c
    have he (a : Cube) :
        rebaseCylAxisDefectPatch (cylInterfaceRetainedOuterDefects H F keep)
          (cylInterfaceRetainedOuterDefects_separated H F keep) (auxiliaryReference S) a = (T) a := by
      by_cases hs : ∃ d ∈ cylInterfaceRetainedOuterDefects H F keep,
          axisPlanePoint 0 a ∈ cylAxisSupportLift Pₛ 0 d.support
      · exact ite_eq_left hs
      · rw [rebaseCylAxisDefectPatch, ite_eq_right hs, cylInterfaceRestrictedIntermediate]
        exact (combineCylAxisDefectFamily_eq_off_support _ _ _ (fun d hd hc => hs ⟨d, hd, hc⟩)).symm
    rw [← he, ← he]
    exact h t c
  exact ⟨ht, cylRebase_periodic_of_periodic _ _ ht⟩

/-- A retained vertical state is a genuine defect over the restricted lower
output of the actual auxiliary history. -/
def auxiliaryRestrictedVerticalDefect
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (d : ↥(cylInterfaceRetainedVerticalDefects X.history keep)) :
    CylAxisDefect Pₛ 2 R := by
  have hdF := (Finset.mem_filter.mp d.2).1
  have hdKeep := (Finset.mem_filter.mp d.2).2.2
  have hLocal (c : Cube) (hc : axisPlanePoint 2 c ∈
        nbhd2 (cylAxisSupportLift Pₛ 2 d.val.support)) :
      (R) c = (H).finalSurface c :=
    (auxiliaryRestrictedLower_neighborhood_eq X hS keep ⟨d.val, hdF⟩ hdKeep
      (squareOfCube c) hc c.2.2).2
  have hAnti := (auxiliaryRestrictedLower_orders X keep).2.2
  have hEnds := (auxiliaryRestrictedLower_verticalEnds X keep hS).2
  have hFiber : HasFiberEnds 2 R := fun c => hEnds (squareOfCube c)
  exact cylRebasedDefect d.1 (auxiliaryRestrictedLower_periodic X keep).2 (tetris_eq_self_of_antitone 2 R hFiber hAnti)
    (fun c hc => hLocal c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist])))
    (cylSingleRebase_vertical_noBubble (isGraphConfiguration_of_antitone2_ends hAnti hEnds)
      hEnds hLocal)

end
end TiltedIsing.Impl.Interface
