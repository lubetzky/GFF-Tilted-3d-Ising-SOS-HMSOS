-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesAtomCarrier
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasBijection

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance atomEquivTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance atomEquivAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The same atom collection as the proved positive grouping, with its actual connected
history values as the finite labels. -/
def sosGrouping_atomSet (p : SosGroupingDecoratedCollection
    (Set.univ : Set (SosExpansionPlaquette φ hφ))) : Finset (SosEnlargedBaseAtom φ hφ) :=
  Finset.univ.image fun P : p.1.1 => (⟨(p.2 P).1, (p.2 P).2.1⟩ : SosEnlargedBaseAtom φ hφ)

/-- Forgetting atom subtype proofs recovers exactly the proved collection's history set. -/
theorem sosGrouping_atomSet_historySet (p : SosGroupingDecoratedCollection
    (Set.univ : Set (SosExpansionPlaquette φ hφ))) :
    Subtype.val '' (sosGrouping_atomSet p : Set (SosEnlargedBaseAtom φ hφ)) = sosGrouping_collectionHistorySet p := by
  ext h
  simp only [sosGrouping_atomSet, Finset.coe_image, Finset.coe_univ, Set.mem_image,
    Set.mem_univ, true_and, sosGrouping_collectionHistorySet, Set.mem_range]
  constructor
  · rintro ⟨a, ⟨P, rfl⟩, rfl⟩
    exact ⟨P, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨⟨(p.2 P).1, (p.2 P).2.1⟩, ⟨P, rfl⟩, rfl⟩

theorem sosGrouping_atomSet_injective :
    Function.Injective (sosGrouping_atomSet (φ := φ) (hφ := hφ)) := by
  intro p q he
  apply sosGrouping_collection_eq_of_historySet
  rw [← sosGrouping_atomSet_historySet, ← sosGrouping_atomSet_historySet, he]

/-- Positive-grouping independence is the base-footprint independence for enlarged grouping. -/
theorem sosGrouping_atomSet_compatible (p : SosGroupingDecoratedCollection
    (Set.univ : Set (SosExpansionPlaquette φ hφ))) :
    EnlargedGas.Compatible sosBaseAtomFootprint (sosGrouping_atomSet p) := by
  intro a ha b hb hab
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hb
  rw [sosBaseAtomFootprint_disjoint_iff, (p.2 P).2.2, (p.2 Q).2.2]
  apply p.1.2.2 P.2 Q.2
  intro he
  have he' : P = Q := Subtype.ext he
  subst Q
  exact hab rfl

/-- Within an independent atom family, an atom is fixed by its exact base footprint. -/
theorem sosAtom_footprint_injOn (F : Finset (SosEnlargedBaseAtom φ hφ))
    (hF : EnlargedGas.Compatible sosBaseAtomFootprint F) :
    Set.InjOn (fun a : SosEnlargedBaseAtom φ hφ => sosExpansionHistoryFootprint a.1)
      (F : Set (SosEnlargedBaseAtom φ hφ)) := by
  intro a ha b hb he
  by_contra hne
  have hd := (sosBaseAtomFootprint_disjoint_iff a b).mp (hF ha hb hne)
  obtain ⟨q, hq⟩ := sosGrouping_componentFootprint_nonempty a.1 (sosBaseAtomComponent a)
  have hqa : q ∈ sosExpansionHistoryFootprint a.1 :=
    sosGrouping_componentOfConnected_footprint a.1 a.2 ▸ hq
  exact Set.disjoint_left.mp hd hqa
    ((congrArg (fun P : Set (SosExpansionPlaquette φ hφ) => q ∈ P) he).mp hqa)

/-- Every compatible finite atom family is an actual decorated source collection. -/
theorem sosGrouping_atomSet_surjective :
    ∀ F : {F : Finset (SosEnlargedBaseAtom φ hφ) // EnlargedGas.Compatible sosBaseAtomFootprint F},
      ∃ p : SosGroupingDecoratedCollection (Set.univ : Set (SosExpansionPlaquette φ hφ)),
        sosGrouping_atomSet p = F.1 := by
  intro F
  let L := F.1.image (fun a => sosExpansionHistoryFootprint a.1)
  have hL (P : L) : ∃ a ∈ F.1, sosExpansionHistoryFootprint a.1 = P.1 := by
    exact Finset.mem_image.mp P.2
  let a (P : L) : SosEnlargedBaseAtom φ hφ := Classical.choose (hL P)
  have ha (P : L) : a P ∈ F.1 ∧ sosExpansionHistoryFootprint (a P).1 = P.1 :=
    Classical.choose_spec (hL P)
  let C : SosExpansionCollection (Set.univ : Set (SosExpansionPlaquette φ hφ)) := ⟨L, by
    constructor
    · intro P hP
      let l : L := ⟨P, hP⟩
      refine ⟨?_, Set.subset_univ _⟩
      have hh := sosGrouping_componentFootprint_connected (a l).1 (sosBaseAtomComponent (a l))
      rw [show sosGrouping_componentFootprint (a l).1 (sosBaseAtomComponent (a l)) =
        sosExpansionHistoryFootprint (a l).1 from sosGrouping_componentOfConnected_footprint (a l).1 (a l).2] at hh
      exact (congrArg (fun A : Set (SosExpansionPlaquette φ hφ) =>
        ((sosExpansionPlaquetteGraph φ hφ).induce A).Connected) (ha l).2).mp hh
    · intro P hP Q hQ hne
      let p : L := ⟨P, hP⟩
      let q : L := ⟨Q, hQ⟩
      have hd := (sosBaseAtomFootprint_disjoint_iff (a p) (a q)).mp
        (F.2 (ha p).1 (ha q).1 (by
          intro he
          exact hne ((ha p).2.symm.trans ((congrArg (fun a => sosExpansionHistoryFootprint a.1) he).trans (ha q).2))))
      have hdpq : Disjoint p.1 q.1 := by
        rwa [(ha p).2, (ha q).2] at hd
      exact hdpq⟩
  let p : SosGroupingDecoratedCollection (Set.univ : Set (SosExpansionPlaquette φ hφ)) :=
    ⟨C, fun P => ⟨(a P).1, (a P).2, (ha P).2⟩⟩
  refine ⟨p, ?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨P, _, hb⟩ := Finset.mem_image.mp hb
    have he : a P = b := Subtype.ext (congrArg Subtype.val hb)
    exact he ▸ (ha P).1
  · intro hb
    let P : L := ⟨sosExpansionHistoryFootprint b.1, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    have he : a P = b := sosAtom_footprint_injOn F.1 F.2 (ha P).1 hb (ha P).2
    exact Finset.mem_image.mpr ⟨P, Finset.mem_univ _, Subtype.ext (congrArg Subtype.val he)⟩

/-- Explicit relabelling of the existing exact source grouping by actual connected histories. -/
def sosGrouping_atomEquiv :
    SosGroupingDecoratedCollection (Set.univ : Set (SosExpansionPlaquette φ hφ)) ≃
      {F : Finset (SosEnlargedBaseAtom φ hφ) // EnlargedGas.Compatible sosBaseAtomFootprint F} :=
  Equiv.ofBijective (fun p => ⟨sosGrouping_atomSet p, sosGrouping_atomSet_compatible p⟩)
    ⟨fun _ _ he => sosGrouping_atomSet_injective (congrArg Subtype.val he), by
      intro F
      obtain ⟨p, hp⟩ := sosGrouping_atomSet_surjective F
      exact ⟨p, Subtype.ext hp⟩⟩

end
end TiltedIsing.Impl.Sos
end
