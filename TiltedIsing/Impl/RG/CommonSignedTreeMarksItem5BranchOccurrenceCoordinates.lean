-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # Recursive requests in the rooted, source-pinned Wick coordinates -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Read the allocated input request in the original ordered Wick
configuration at the fixed first-source anchor. -/
def item5PinnedBranchChildRequest {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (owner : Fin (m + 1) → Fin r)
    {u : Pt} (p : (Fin N → JetLeg × Pt) × Item5PinnedSources m u)
    (i : Fin r) : Item5RemainderSlot :=
  let e := List.ofFn p.2.val
  let f := fun j : Fin e.length => owner (Fin.cast List.length_ofFn j)
  ⟨subword e f i, (a.words i).length, fun k => (p.1 ((a.words i).get k)).1,
    fun k => (p.1 ((a.words i).get k)).2⟩

/-- The input request in rooted branch coordinates uses the same ordered
allocation, with the child translated by its own physical field pivot. -/
def item5RootedBranchChildRequest {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (i : Fin r) : Item5RemainderSlot :=
  (⟨(item5AllocationSlots owner i).map (z i).2, (a.words i).length,
    fun k => ((z i).1.val k).1, fun k => ((z i).1.val k).2⟩ : Item5RemainderSlot).translateSources
      (item5BranchAbsolutePivot u z x i)

/-- Reindex the entire child occurrence tuple along the ordered Wick
placement equivalence. The family may depend on the selected child
and its exact query. Taking the family to be a cutoff subtype retains
membership, including the allocated child of a marked occurrence. -/
noncomputable def item5RootedBranchOccurrenceEquiv {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (I : Fin r → Item5RemainderSlot → Type) :
    (Σ p : ((i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i) ×
        {x : Fin r → Pt // x (owner 0) = 0},
      (i : Fin r) → I i (item5RootedBranchChildRequest a pivot owner u p.1 p.2 i)) ≃
    (Σ p : (Fin N → JetLeg × Pt) × Item5PinnedSources m u,
      (i : Fin r) → I i (item5PinnedBranchChildRequest a owner p i)) :=
  Equiv.sigmaCongr (item5PinnedBranchEquiv a pivot owner u).symm fun p =>
    Equiv.piCongrRight fun i =>
      Equiv.cast (congrArg (I i) (item5PinnedBranchEquiv_symm_childSlot
        a pivot owner u p.1 p.2 i).symm)

/-- Reindexing keeps the original complete Wick placement as its outer
coordinate, so the full signed covariance can be evaluated there. -/
theorem item5RootedBranchOccurrenceEquiv_placement {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (I : Fin r → Item5RemainderSlot → Type)
    (p : ((i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i) ×
        {x : Fin r → Pt // x (owner 0) = 0})
    (v : (i : Fin r) → I i (item5RootedBranchChildRequest a pivot owner u p.1 p.2 i)) :
    (item5RootedBranchOccurrenceEquiv a pivot owner u I ⟨p, v⟩).1 =
      (item5PinnedBranchEquiv a pivot owner u).symm p := rfl

/-- Regrouping the Wick placement keeps every child occurrence's cutoff
gate, coefficient and segment weight. The tag choice can be read
with the same weight on either side of the reindexing. -/
theorem item5RootedBranchOccurrenceEquiv_childMass {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (A : Fin r → Item5RemainderSlot → Item5AddressFamily)
    (p : ((i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i) ×
        {x : Fin r → Pt // x (owner 0) = 0})
    (v : (i : Fin r) → (A i (item5RootedBranchChildRequest a pivot owner u p.1 p.2 i)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (i : Fin r) :
    let out := item5RootedBranchOccurrenceEquiv a pivot owner u (fun i s => (A i s).Ix) ⟨p, v⟩
    Item5RemainderSlot.trimOccurrenceMass (A i (item5PinnedBranchChildRequest a owner out.1 i))
      F w W (out.2 i) =
      Item5RemainderSlot.trimOccurrenceMass (A i (item5RootedBranchChildRequest a pivot owner u p.1 p.2 i))
        F w W (v i) := by
  intro out
  let B := A i
  let s := item5PinnedBranchChildRequest a owner out.1 i
  let t := item5RootedBranchChildRequest a pivot owner u p.1 p.2 i
  have h : s = t := item5PinnedBranchEquiv_symm_childSlot a pivot owner u p.1 p.2 i
  have hv : HEq (out.2 i) (v i) := cast_heq (congrArg (fun q => (B q).Ix) h.symm) (v i)
  exact Item5CenteredAddress.trimOccurrenceMass_eq_of_heq (congrArg B h) F w W hv

end TiltedIsing.Impl.RG.Packet3
