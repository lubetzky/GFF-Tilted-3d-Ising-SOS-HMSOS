-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTupleGeometry
import Mathlib.Tactic

/-! # The geometry of a native field history

A native field history whose total length `uvSectionFieldLength` is defined has every primitive
support vertex and every slot site at root-centred owner distance at most the length minus one
from the pinned root (`uvSectionFieldLength_ownerDist_le`). The distance is propagated from the
site that emits into the root leg (`uvSectionRootLegDisplacement_eq`) along a path of the spanning
tree by `UVNativeTupleHistory.ownerDist_le_of_mem_support`. In particular a history of length
below a quarter of the systole has the owner lifts of all its primitives in `uvSectionBall`, and a
primitive with an owner lift outside the ball forces the length to be at least a quarter of the
systole (Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

section Field

variable {T : RGTorusShape} {k d : ℕ}

/-- The sum over the emitting slots of the terms selected by the root slot is one of the terms. -/
theorem uvSection_sum_rootSlot {n d : ℕ} (e : d = n) (σ : Equiv.Perm (Fin d)) (hd : 0 < d)
    (f : Fin n → ℝ) :
    ∃ s : Fin n, (∑ s : Fin n, if (σ (Fin.cast e.symm s)).val = 0 then f s else 0) = f s := by
  subst e
  refine ⟨σ.symm ⟨0, hd⟩, ?_⟩
  rw [Finset.sum_eq_single (σ.symm ⟨0, hd⟩)]
  · simp
  · intro s _ hne
    have : (σ s).val ≠ 0 := by
      intro h0
      apply hne
      have h1 : σ s = ⟨0, hd⟩ := Fin.ext h0
      rw [← h1]
      simp
    simp [this]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The root-leg displacement is the owner distance of the site of an emitting slot when the
degree matches and there is a root slot. -/
theorem uvSectionRootLegDisplacement_eq (root : HexCoord) (σ : Equiv.Perm (Fin d))
    (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d) :
    ∃ s : Fin (physicalT3OuterEmittedDegree h.val),
      uvSectionRootLegDisplacement T root σ h = uvSectionOwnerDist T root
        (rgBerezinCoordinateIndex T (physicalT3OuterEmittingLabel h.val s).1) := by
  let f : Fin (physicalT3OuterEmittedDegree h.val) → ℝ := fun s => uvSectionOwnerDist T root
    (rgBerezinCoordinateIndex T (physicalT3OuterEmittingLabel h.val s).1)
  have hex := uvSection_sum_rootSlot (n := physicalT3OuterEmittedDegree h.val) e σ hd f
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, ?_⟩
  unfold uvSectionRootLegDisplacement
  simp only [dite_eq_left e]
  exact hs

/-- Geometry lemma. If the total length of a native field history at the slot assignment `σ` is
`L`, the degree matches and there is a root slot, then every support vertex of every primitive has
its root-centred owner within `L - 1` of the pinned root. -/
theorem uvSectionFieldLength_ownerDist_le {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hT : T ∈ D.tori) (root : HexCoord) (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d) {L : ℝ}
    (hL : uvSectionFieldLength D hT root σ h = some L) {i : Fin (k+1)}
    {z : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport (h.val.1 i)) :
    uvSectionOwnerDist T root z.1 ≤ L - 1 := by
  unfold uvSectionFieldLength at hL
  dsimp only at hL
  split_ifs at hL with hs
  obtain rfl := Option.some.inj hL
  have hex := uvSectionRootLegDisplacement_eq root σ h e hd
  obtain ⟨s, hs₀⟩ := hex
  let slot := firstTreeRoleExternalSlot (firstTreeChoiceRole (fun j =>
    (firstTreeInputSlotLabel (physicalTorusOuterWords h.val.1) j).2 != 0) h.val.2.1.val)
    h.val.2.1.property s
  have hx₀ := uvNativeSlotSite_mem (P := h.val.1) slot
  have hmain := UVNativeTupleHistory.ownerDist_le_of_mem_support (P := h.val.1) (J := J[T])
    D hT root (uvFieldHistoryTree h) hs hx₀ hz
  have hroot : uvSectionOwnerDist T root (uvNativeSlotSite h.val.1 slot).1 =
      uvSectionRootLegDisplacement T root σ h := hs₀.symm
  linarith

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (hT : T ∈ D.tori) (root : HexCoord)
  (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
  (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d) {L : ℝ}
  (hL : uvSectionFieldLength D hT root σ h = some L)

include hL e hd in
/-- Every slot site of the history has its root-centred owner within `L - 1` of the root. -/
theorem uvSectionFieldLength_slotSite_ownerDist_le
    (s : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords h.val.1)))) :
    uvSectionOwnerDist T root (uvNativeSlotSite h.val.1 s).1 ≤ L - 1 :=
  uvSectionFieldLength_ownerDist_le D hT root σ h e hd hL (uvNativeSlotSite_mem s)

include hL e hd in
/-- Every emitting site of the history has its root-centred owner within `L - 1` of the root. -/
theorem uvSectionFieldLength_emitter_ownerDist_le (s : Fin (physicalT3OuterEmittedDegree h.val)) :
    uvSectionOwnerDist T root
      (rgBerezinCoordinateIndex T (physicalT3OuterEmittingLabel h.val s).1) ≤ L - 1 :=
  uvSectionFieldLength_slotSite_ownerDist_le D hT root σ h e hd hL
    (firstTreeRoleExternalSlot (firstTreeChoiceRole (fun j =>
      (firstTreeInputSlotLabel (physicalTorusOuterWords h.val.1) j).2 != 0) h.val.2.1.val)
      h.val.2.1.property s)

omit hL e hd in
/-- The owners of two sites are at most the sum of their distances from the root apart. -/
theorem uvSectionOwners_sub_norm_le (x y : HexCoord ⧸ rgPeriodLattice T.basis) :
    momentumNorm (rgIntegerDisplacement (uvSectionOwners T root x - uvSectionOwners T root y)) ≤
      uvSectionOwnerDist T root x + uvSectionOwnerDist T root y := by
  have heq : rgIntegerDisplacement (uvSectionOwners T root x - uvSectionOwners T root y) =
      rgIntegerDisplacement (uvSectionOwners T root x - root) +
        -rgIntegerDisplacement (uvSectionOwners T root y - root) := by
    simp only [rgIntegerDisplacement_sub']
    abel
  rw [heq]
  refine (uvMomentumNorm_add_le _ _).trans ?_
  rw [uvMomentumNorm_neg]
  exact le_rfl

include hL e hd in
/-- Any two slot sites of the history have their root-centred owners within `2 * (L - 1)` of
each other. -/
theorem uvSectionFieldLength_slotSite_owners_sub_le
    (s s' : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords h.val.1)))) :
    momentumNorm (rgIntegerDisplacement (uvSectionOwners T root (uvNativeSlotSite h.val.1 s).1 -
      uvSectionOwners T root (uvNativeSlotSite h.val.1 s').1)) ≤ 2 * (L - 1) := by
  have h1 := uvSectionFieldLength_slotSite_ownerDist_le D hT root σ h e hd hL s
  have h2 := uvSectionFieldLength_slotSite_ownerDist_le D hT root σ h e hd hL s'
  have h3 := uvSectionOwners_sub_norm_le (T := T) root (uvNativeSlotSite h.val.1 s).1
    (uvNativeSlotSite h.val.1 s').1
  linarith

include hL e hd in
/-- A history of length below a quarter of the systole has the owner lift of every support vertex
of every primitive in `uvSectionBall`. -/
theorem uvSectionFieldLength_mem_ball_of_lt {i : Fin (k+1)}
    {z : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport (h.val.1 i)) (hlt : L < vacuumTreeSystole T / 4) :
    (uvSectionOwners T root z.1, z.2) ∈ uvSectionBall T root := by
  rw [mem_uvSectionBall]
  have := uvSectionFieldLength_ownerDist_le D hT root σ h e hd hL hz
  change uvSectionOwnerDist T root z.1 < _
  linarith

include hL e hd in
/-- A primitive support vertex whose owner lift lies outside `uvSectionBall` forces the length to be
at least a quarter of the systole. -/
theorem uvSectionFieldLength_ge_of_not_mem_ball {i : Fin (k+1)}
    {z : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport (h.val.1 i))
    (hout : (uvSectionOwners T root z.1, z.2) ∉ uvSectionBall T root) :
    vacuumTreeSystole T / 4 ≤ L := by
  by_contra hlt
  exact hout (uvSectionFieldLength_mem_ball_of_lt D hT root σ h e hd hL hz (not_le.mp hlt))

end Field

end TiltedIsing.Impl.RG.Packet3
