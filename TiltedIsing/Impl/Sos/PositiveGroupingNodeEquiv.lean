-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeUniqueness

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

theorem sosGrouping_collectionPatterns_eq_image
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W) :
    (p.1.1 : Set (Set (SosExpansionPlaquette φ hφ))) =
      sosExpansionHistoryFootprint '' sosGrouping_collectionHistorySet p := by
  ext P
  constructor
  · intro hP
    exact ⟨(p.2 ⟨P, hP⟩).1, ⟨⟨P, hP⟩, rfl⟩, (p.2 ⟨P, hP⟩).2.2⟩
  · rintro ⟨h, ⟨Q, hQ⟩, hP⟩
    have he : Q.1 = P := (p.2 Q).2.2.symm.trans
      ((congrArg sosExpansionHistoryFootprint hQ).trans hP)
    exact he ▸ Q.2

/-- Because each component state records its exact footprint, its state set determines
both the finite collection and the state at every pattern label. -/
theorem sosGrouping_collection_eq_of_historySet
    {W : Set (SosExpansionPlaquette φ hφ)} (p q : SosGroupingDecoratedCollection W)
    (hs : sosGrouping_collectionHistorySet p = sosGrouping_collectionHistorySet q) : p = q := by
  have hFval : p.1.1 = q.1.1 := Finset.coe_inj.mp (by
    rw [sosGrouping_collectionPatterns_eq_image, sosGrouping_collectionPatterns_eq_image, hs])
  have hF : p.1 = q.1 := Subtype.ext hFval
  rcases p with ⟨F, S⟩
  rcases q with ⟨G, T⟩
  dsimp only at hF
  cases hF
  change Set.range (fun P => (S P).1) = Set.range (fun P => (T P).1) at hs
  apply congrArg (fun R : ∀ P : F.1, SosExpansionComponentHistory P.1 =>
    (⟨F, R⟩ : SosGroupingDecoratedCollection W))
  funext P
  apply Subtype.ext
  have hm : (S P).1 ∈ Set.range (fun Q => (T Q).1) := hs ▸ ⟨P, rfl⟩
  obtain ⟨Q, hQ⟩ := hm
  have hPQ : P.1 = Q.1 := (S P).2.2.symm.trans
    ((congrArg sosExpansionHistoryFootprint hQ).symm.trans (T Q).2.2)
  have hpq : P = Q := Subtype.ext hPQ
  subst Q
  exact hQ.symm

/-- Every canonical component of an independently assembled collection is exactly one of
its prescribed histories, and every prescribed history occurs. -/
theorem sosGrouping_assemble_historySet
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W) :
    sosGrouping_collectionHistorySet (sosGrouping_decompose W (sosGrouping_assemble p)) =
      sosGrouping_collectionHistorySet p := by
  let X := sosGrouping_collectionComponents p
  let hd := sosGrouping_collectionComponents_disjoint p
  let H := sosIndependentInsertedHistory Finset.univ X hd
  rw [sosGrouping_decompose_historySet]
  change Set.range (fun C : (historyOverlapGraph H).ConnectedComponent =>
    (sosGrouping_componentHistory H C).1) = _
  have hstate (i : {i : p.1.1 // i ∈ (Finset.univ : Finset p.1.1)}) :
      (sosGrouping_componentHistory H (sosGrouping_insertedComponent Finset.univ X hd i)).1 =
        (p.2 i.1).1 := by
    change sosGrouping_insertedRestriction Finset.univ X hd i = (p.2 i.1).1
    exact (sosGrouping_insertedRestriction_eq Finset.univ X hd i).trans
      (sosGrouping_componentOfConnected_history _ _)
  ext h
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨i, rfl⟩ := (sosGrouping_insertedComponent_bijective Finset.univ X hd).2 C
    exact ⟨i.1, (hstate i).symm.trans hC⟩
  · rintro ⟨P, hP⟩
    let i : {i : p.1.1 // i ∈ (Finset.univ : Finset p.1.1)} := ⟨P, Finset.mem_univ _⟩
    exact ⟨sosGrouping_insertedComponent Finset.univ X hd i, (hstate i).trans hP⟩

theorem sosGrouping_decompose_assemble
    {W : Set (SosExpansionPlaquette φ hφ)} (p : SosGroupingDecoratedCollection W) :
    sosGrouping_decompose W (sosGrouping_assemble p) = p :=
  sosGrouping_collection_eq_of_historySet _ _ (sosGrouping_assemble_historySet p)

/-- The explicit source grouping bijection: decompose actual histories into their canonical
isolated components; insert any collection of component histories with disjoint footprints.
The maps preserve the window restriction and retain all defect states (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
noncomputable def sosPositiveGrouping_equiv (W : Set (SosExpansionPlaquette φ hφ)) :
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ W h} ≃
      SosGroupingDecoratedCollection W where
  toFun := sosGrouping_decompose W
  invFun := sosGrouping_assemble
  left_inv h := sosGrouping_decompose_injective W
    (sosGrouping_decompose_assemble (sosGrouping_decompose W h))
  right_inv := sosGrouping_decompose_assemble

end TiltedIsing.Impl.Sos

end
