-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeCollection

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The sole component footprint of a connected history is its entire carried footprint. -/
theorem sosGrouping_componentOfConnected_footprint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (hc : (historyOverlapGraph h).Connected) :
    sosGrouping_componentFootprint h (sosGrouping_componentOfConnected h hc).component =
      sosExpansionHistoryFootprint h := by
  have hh := sosGrouping_singleComponent_footprint h
    (sosGrouping_componentOfConnected h hc).component
  change sosExpansionHistoryFootprint
    (sosIndependentHistoryComponentHistory (sosGrouping_componentOfConnected h hc)) = _ at hh
  rw [sosGrouping_componentOfConnected_history] at hh
  exact hh.symm

/-- Disjoint quotient patterns imply disjoint common-lift footprints of their components. -/
theorem sosGrouping_physical_disjoint_of_quotient
    (X Y : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : Disjoint (sosGrouping_componentFootprint X.history X.component)
      (sosGrouping_componentFootprint Y.history Y.component)) :
    Disjoint (sosIndependentHistoryComponentFootprint X)
      (sosIndependentHistoryComponentFootprint Y) := by
  apply Set.disjoint_left.mpr
  intro r hrX hrY
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let x : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r,
      r, historyFootprint_subset X.history X.component hrX, rfl⟩
  have hX : e.symm x ∈ sosGrouping_componentFootprint X.history X.component := by
    rw [sosGrouping_componentFootprint_eq_physical]
    exact ⟨x, ⟨r, hrX, rfl⟩, rfl⟩
  have hY : e.symm x ∈ sosGrouping_componentFootprint Y.history Y.component := by
    rw [sosGrouping_componentFootprint_eq_physical]
    exact ⟨x, ⟨r, hrY, rfl⟩, rfl⟩
  exact Set.disjoint_left.mp hd hX hY

/-- Interpret each coefficient state in a decorated collection as its sole independent
component; the host is the actual coefficient history, not an additional summation label. -/
noncomputable def sosGrouping_collectionComponents
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W)
    (P : p.1.1) : SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ :=
  sosGrouping_componentOfConnected (p.2 P).1 (p.2 P).2.1

theorem sosGrouping_collectionComponents_disjoint
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W) :
    ∀ P ∈ (Finset.univ : Finset p.1.1), ∀ Q ∈ (Finset.univ : Finset p.1.1), P ≠ Q →
      Disjoint (sosIndependentHistoryComponentFootprint (sosGrouping_collectionComponents p P))
        (sosIndependentHistoryComponentFootprint (sosGrouping_collectionComponents p Q)) := by
  intro P _ Q _ hne
  apply sosGrouping_physical_disjoint_of_quotient
  change Disjoint
    (sosGrouping_componentFootprint (p.2 P).1
      (sosGrouping_componentOfConnected (p.2 P).1 (p.2 P).2.1).component)
    (sosGrouping_componentFootprint (p.2 Q).1
      (sosGrouping_componentOfConnected (p.2 Q).1 (p.2 Q).2.1).component)
  rw [sosGrouping_componentOfConnected_footprint, sosGrouping_componentOfConnected_footprint,
    (p.2 P).2.2, (p.2 Q).2.2]
  exact p.1.2.2 P.2 Q.2 (fun he => hne (Subtype.ext he))

/-- Independent insertion of all states in a source collection yields an actual history
with precisely the required window restriction (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
noncomputable def sosGrouping_assemble
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W) :
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ W h} := by
  let X := sosGrouping_collectionComponents p
  let hd := sosGrouping_collectionComponents_disjoint p
  let H := sosIndependentInsertedHistory Finset.univ X hd
  refine ⟨H, (sosExpansionHistoryFootprint_subset_iff H W).mp ?_⟩
  rw [← sosGrouping_componentFootprint_union]
  apply Set.iUnion_subset
  intro C
  obtain ⟨i, rfl⟩ := (sosGrouping_insertedComponent_bijective Finset.univ X hd).2 C
  rw [sosGrouping_insertedComponent_quotientFootprint]
  have hstate : sosIndependentHistoryComponentHistory (X i.1) = (p.2 i.1).1 :=
    sosGrouping_componentOfConnected_history _ _
  rw [hstate, (p.2 i.1).2.2]
  exact (p.1.2.1 i.1.1 i.1.2).2

end TiltedIsing.Impl.Sos

end
