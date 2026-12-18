-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnComponent
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Cross-history separation of the first inverse sorting states

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. Two outer states whose supports touch
must read a common dot on the matching reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S

/-- The union of the expanded footprints of an auxiliary history on one cylinder. -/
def auxiliaryHistoryExpandedFaces : Finset (CylOrientedFace Pₛ) :=
  Finset.univ.biUnion (auxiliaryHistoryExpandedFootprint X)

/-- A reference face of an actual outer state belongs to the history's expanded window. -/
theorem auxiliaryOuterFootprint_subset_expandedFaces
    (a : CylHistoryOuterDefect X.history.lower) :
    cylOrientedFace Pₛ '' cylHistoryOuterFootprint X.history.lower a ⊆
      (auxiliaryHistoryExpandedFaces X : Set _) := by
  intro z hz
  let H := X.history.lower
  let F := X.history.verticalDefects
  let d : CylHistoryDefect H := Sum.inl a
  let o := cylInterfaceLowerBaseObject H F d
  let B := (cylInterfaceBaseOverlapGraph H F).connectedComponentMk o
  apply Finset.mem_biUnion.mpr
  refine ⟨B, Finset.mem_univ _, auxiliaryHistoryExpandedFootprint_contains_old X B ?_⟩
  obtain ⟨q, hq, rfl⟩ := hz
  refine ⟨q, Set.mem_iUnion₂.mpr ⟨o,
    (SimpleGraph.ConnectedComponent.mem_supp_iff B o).mpr rfl, ?_⟩, rfl⟩
  exact cylHistoryAssignedFootprint_subset_component H d hq

/-- Two outer states of actual auxiliary histories with disjoint expanded windows
have disjoint and nonadjacent cylinder supports. -/
theorem auxiliaryOuterSupports_cross_separated (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
    (a : CylHistoryOuterDefect X.history.lower) (b : CylHistoryOuterDefect Y.history.lower)
    (x y : CylAxisSquareTorus Pₛ 0) (hx : x ∈ a.val.support) (hy : y ∈ b.val.support) :
    ¬ (x = y ∨ CylAxisQuotientSqStarAdj Pₛ 0 x y) := by
  intro hxy
  have hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 ≠ 0 := fun hz => by
    have ham : X.history.lower.outerDefects.Nonempty := ⟨a.val, a.2⟩
    rw [(auxiliaryHistory_inactiveDefects X).1 hz] at ham
    exact Finset.not_nonempty_empty ham
  obtain ⟨v, w, hv, hw, hnear⟩ :
      ∃ v w : Square, (QuotientAddGroup.mk v : CylAxisSquareTorus Pₛ 0) = x ∧
        QuotientAddGroup.mk w = y ∧ (v = w ∨ SqStarAdj v w) := by
    rcases hxy with rfl | hxy
    · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨v, v, hv, hv, Or.inl rfl⟩
    · obtain ⟨v, w, hv, hw, hh⟩ := hxy
      exact ⟨v, w, hv, hw, Or.inr hh⟩
  have hvA : v ∈ cylAxisSupportLift Pₛ 0 a.val.support := by
    change QuotientAddGroup.mk v ∈ a.val.support
    rwa [hv]
  have hwB : w ∈ cylAxisSupportLift Pₛ 0 b.val.support := by
    change QuotientAddGroup.mk w ∈ b.val.support
    rwa [hw]
  have hvB : v ∈ nbhd2 (cylAxisSupportLift Pₛ 0 b.val.support) := by
    apply mem_nbhd2_of_sqStarDist_le hwB
    rcases hnear with rfl | hnear
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, hnear.2]
      decide
  have hvA' : v ∈ nbhd2 (cylAxisSupportLift Pₛ 0 a.val.support) :=
    mem_nbhd2_of_sqStarDist_le hvA (by simp [sqStarDist_eq_supDist])
  obtain ⟨c, hc, ht, hf⟩ := axisReferenceDot_exists 0 ref
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) 0)
    (auxiliaryReference_hasFiberEnds S 0 hn) v
  let q : OrientedReferenceFace := ((c, 0), true)
  have hface : q ∈ orientedReferenceFaces ref :=
    ⟨by change ref c ≠ ref (c + TiltedIsing.unitVec 0); simp [ht, hf], ht⟩
  have he : axisPlanePoint 0 (c + TiltedIsing.unitVec 0) = v := by
    simpa [axisPlanePoint, TiltedIsing.unitVec] using hc
  exact Finset.disjoint_left.mp h
    (auxiliaryOuterFootprint_subset_expandedFaces X a ⟨q, ⟨hface, hc ▸ hvA', he ▸ hvA'⟩, rfl⟩)
    (auxiliaryOuterFootprint_subset_expandedFaces Y b ⟨q, ⟨hface, hc ▸ hvB, he ▸ hvB⟩, rfl⟩)

/-- The first-stage union of two actual histories with disjoint expanded windows
is a separated family on the common cylinder. -/
theorem auxiliaryOuterFamily_union_separated (Y : AuxiliaryInterfaceHistory S)
    (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y)) :
    CylAxisDefectFamilySeparated (X.history.lower.outerDefects ∪ Y.history.lower.outerDefects) := by
  intro a ha b hb hne x hx y hy
  rcases Finset.mem_union.mp ha with hax | hay <;> rcases Finset.mem_union.mp hb with hbx | hby
  · exact X.history.lower.outerSeparated a hax b hbx hne x hx y hy
  · exact auxiliaryOuterSupports_cross_separated X Y h ⟨a, hax⟩ ⟨b, hby⟩ x y hx hy
  · exact auxiliaryOuterSupports_cross_separated Y X h.symm ⟨a, hay⟩ ⟨b, hbx⟩ x y hx hy
  · exact Y.history.lower.outerSeparated a hay b hby hne x hx y hy

end
end TiltedIsing.Impl.Interface
