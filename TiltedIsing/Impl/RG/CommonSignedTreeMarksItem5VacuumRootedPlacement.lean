-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceCoordinates

import Mathlib.Tactic

/-! # Source-pinned placements of complete vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.SourceRGVacuumColorDatum

open Packet3

/-- The full placement of a vacuum datum has exactly its contracted
slots. This equality is used to transport the placement as a whole. -/
theorem vacuumSlotCount {r : ℕ} (d : SourceRGVacuumColorDatum r) :
    (vacuumPairs d + vacuumPairs d) +
      firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external =
      vacuumPairs d + vacuumPairs d := by
  rw [d.vacuum, Nat.add_zero]

/-- Complete labelled centers are equivalent to the full Wick placement
because a vacuum row has no external slots. -/
@[expose] noncomputable def vacuumCentersEquiv {r : ℕ} (d : SourceRGVacuumColorDatum r) :=
  Equiv.arrowCongr (finCongr d.vacuumSlotCount.symm) (Equiv.refl (JetLeg × Pt))

/-- On the actual centered evaluator, extending the centers to the
vacuum placement is precisely the center equivalence. -/
theorem vacuumCentersEquiv_apply {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (z : Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) :
    d.vacuumCentersEquiv z =
      jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
        (fun i => (Fin.cast d.vacuum i).elim0) := by
  exact (Fin.append_right_nil z _ d.vacuum).symm

/-- Pick each child's first field slot and root the full placement at the
child that owns the first source. All other child pivots remain free. -/
@[expose] def vacuumPivot {r : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r) :
    Fin (d.family.words i).length :=
  ⟨0, by rw [d.length]; omega⟩

/-- Reindex all centers and pinned edges of an actual complete vacuum
label by the independent relative child configurations and rooted
placements. The allocation is kept in its original order. -/
@[expose] noncomputable def vacuumPinnedPlacementEquiv {r m : ℕ}
    (d : SourceRGVacuumColorDatum r) (owner : Fin (m + 1) → Fin r) (u : Pt) :=
  (Equiv.prodCongr d.vacuumCentersEquiv (Equiv.refl (Item5PinnedSources m u))).trans
    (item5PinnedBranchEquiv d.family d.vacuumPivot owner u)

/-- Restoring the original vacuum centers and then running the centered
evaluator gives the exact complete placement used by the rooted Wick
channel. The source tuple is unchanged by the center equivalence. -/
theorem vacuumPinnedPlacementEquiv_symm_complete {r m : ℕ}
    (d : SourceRGVacuumColorDatum r) (owner : Fin (m + 1) → Fin r) (u : Pt)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    let p := (d.vacuumPinnedPlacementEquiv owner u).symm (z, x)
    (jetKernelOneStepOccurrences p.1 (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0), p.2) =
      (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x) := by
  intro p
  rw [← d.vacuumCentersEquiv_apply]
  exact (Equiv.prodCongr d.vacuumCentersEquiv (Equiv.refl (Item5PinnedSources m u))).apply_symm_apply _

/-- The actual original child query after restoring the vacuum centers
and the pinned word is the relative request evaluated at its own child
pivot. This works at every arity, including a complete unary vacuum
contraction. -/
theorem vacuumPinnedPlacementEquiv_symm_childSlot {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx d.family)
    (components : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
    (mark : Item5WickMark h) (i : Fin (r + 1)) :
    let p := (d.vacuumPinnedPlacementEquiv owner u).symm (z, x)
    let e := List.ofFn p.2.val
    let addr : Item5CenteredAddress d.family e :=
      ⟨fun k => owner (Fin.cast List.length_ofFn k), h, p.1, components, mark⟩
    addr.childSlot (fun j => (Fin.cast d.vacuum j).elim0)
      (fun j => (Fin.cast d.vacuum j).elim0) i =
      item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i := by
  intro p e addr
  let full := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let packed := (jetKernelOneStepOccurrences p.1 (fun j => (Fin.cast d.vacuum j).elim0)
    (fun j => (Fin.cast d.vacuum j).elim0), p.2)
  have hp : packed = full := d.vacuumPinnedPlacementEquiv_symm_complete owner u z x
  calc
    _ = item5PinnedBranchChildRequest d.family owner packed i := rfl
    _ = item5PinnedBranchChildRequest d.family owner full i :=
      congrArg (fun a => item5PinnedBranchChildRequest d.family owner a i) hp
    _ = _ := item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i

end TiltedIsing.Impl.RG.SourceRGVacuumColorDatum
