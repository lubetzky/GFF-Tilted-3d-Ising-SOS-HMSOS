-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeInsertion

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {ι : Type*}

/-- Defect labels of a finite collection, retaining the component to which each belongs. -/
abbrev SosGroupingInsertionIndex (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :=
  Σ i : {i // i ∈ I}, HistoryDefect (sosIndependentHistoryComponentHistory (X i.1))

/-- Inserted outer labels use the union of the original outer subfamilies; inserted inner
labels use the canonical rebase to the joint intermediate. -/
noncomputable def sosGrouping_insertedLabelMap (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    SosGroupingInsertionIndex I X → HistoryDefect (sosIndependentInsertedHistory I X hd)
  | ⟨i, Sum.inl a⟩ => Sum.inl ⟨a.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, a.2⟩⟩
  | ⟨i, Sum.inr g⟩ => Sum.inr (sosGrouping_insertedInner I X hd ⟨i, g⟩)

/-- Independent insertion neither loses nor duplicates a defect label. -/
theorem sosGrouping_insertedLabelMap_bijective (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    Function.Bijective (sosGrouping_insertedLabelMap I X hd) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hv := congrArg
          (fun a : HistoryOuterDefect (sosIndependentInsertedHistory I X hd) => a.1)
          (Sum.inl.inj hab)
        have hij : i = j := by
          apply Subtype.ext
          by_contra hne
          exact Finset.disjoint_left.mp
            (sosIndependentOuterFamily_pairwiseDisjoint I X hd i.2 j.2 hne)
            a.2 (hv.symm ▸ b.2)
        cases hij
        have ha : a = b := Subtype.ext hv
        subst b
        rfl
      | inr b => cases hab
    | inr a =>
      cases b with
      | inl b => cases hab
      | inr b =>
        have he := sosIndependentRebasedInnerDefect_injective I X hd
          (Classical.choose (sosIndependentOuterFamily_intermediate I X hd))
          (Classical.choose_spec (sosIndependentOuterFamily_intermediate I X hd)).1
          (congrArg Subtype.val (Sum.inr.inj hab))
        exact congrArg (fun g : SosIndependentInnerIndex I X =>
          (⟨g.1, Sum.inr g.2⟩ : SosGroupingInsertionIndex I X)) he
  · intro d
    cases d with
    | inl a =>
      obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp a.2
      exact ⟨⟨⟨i, hi⟩, Sum.inl ⟨a.1, ha⟩⟩, rfl⟩
    | inr g =>
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp g.2
      exact ⟨⟨a.1, Sum.inr a.2⟩, congrArg Sum.inr (Subtype.ext ha)⟩

noncomputable def sosGrouping_insertedLabelEquiv (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    SosGroupingInsertionIndex I X ≃ HistoryDefect (sosIndependentInsertedHistory I X hd) :=
  Equiv.ofBijective _ (sosGrouping_insertedLabelMap_bijective I X hd)

/-- Every assigned footprint is retained exactly by the inserted-label equivalence. -/
theorem sosGrouping_insertedLabelEquiv_footprint (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (a : SosGroupingInsertionIndex I X) :
    historyAssignedFootprint (sosIndependentInsertedHistory I X hd)
        (sosGrouping_insertedLabelEquiv I X hd a) =
      historyAssignedFootprint (sosIndependentHistoryComponentHistory (X a.1.1)) a.2 := by
  rcases a with ⟨i, a | g⟩
  · rfl
  · exact sosGrouping_insertedCarriedFootprint I X hd ⟨i, g⟩

theorem sosGrouping_localAssignedFootprint_subset (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (a : SosGroupingInsertionIndex I X) :
    historyAssignedFootprint (sosIndependentHistoryComponentHistory (X a.1.1)) a.2 ⊆
      sosIndependentHistoryComponentFootprint (X a.1.1) := by
  rcases a with ⟨i, a | g⟩
  · exact sosIndependentHistoryComponent_outerFootprint_subset (X i.1) a
  · exact sosIndependentComponent_carriedInnerFootprint_subset X i.1 g

/-- Overlap in the inserted history never joins distinct independently inserted components. -/
theorem sosGrouping_insertedAdj_same_owner (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (a b : SosGroupingInsertionIndex I X)
    (hab : (historyOverlapGraph (sosIndependentInsertedHistory I X hd)).Adj
      (sosGrouping_insertedLabelEquiv I X hd a) (sosGrouping_insertedLabelEquiv I X hd b)) :
    a.1 = b.1 := by
  apply Subtype.ext
  by_contra hne
  obtain ⟨q, hqa, hqb⟩ := hab.2
  rw [sosGrouping_insertedLabelEquiv_footprint] at hqa hqb
  exact Set.disjoint_left.mp (hd _ a.1.2 _ b.1.2 hne)
    (sosGrouping_localAssignedFootprint_subset I X a hqa)
    (sosGrouping_localAssignedFootprint_subset I X b hqb)

end TiltedIsing.Impl.Sos

end
