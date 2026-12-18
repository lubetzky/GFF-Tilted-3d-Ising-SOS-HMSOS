-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeUnaryLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow
import Mathlib.Tactic

/-! # A total length on the native field histories

The native field histories `UVNativeFieldHistory T k` are the tuple histories of
`UVNativeTupleHistory` with the zero outgoing assignment. This file records that carrier bridge and
defines a total length on the field carrier: the registered internal lengths of the primitives, the
shortest selected tree lines, the displacement of the root leg from the pinned root, and the
margin one. The first two summands are `UVNativeTupleHistory.regularLength` on the regular class
(`uvSectionFieldLength_eq_regularLength`); a history with an oversized primitive has no length.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- The tuple history underlying a native field history. -/
@[expose] def uvFieldHistoryTree {T : RGTorusShape} {k : ℕ} (h : UVNativeFieldHistory T k) :
    UVNativeTupleHistory h.val.1 :=
  ⟨h.val.2.1, h.val.2.2.1, h.val.2.2.2.1⟩

/-- A tuple history with the zero outgoing assignment is a native field history. -/
@[expose] noncomputable def uvFieldHistoryOfTree {T : RGTorusShape} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J[T]} (t : UVNativeTupleHistory P) :
    UVNativeFieldHistory T k :=
  ⟨t.assign (n := 1) 0, rfl⟩

/-- The carrier bridge: native field histories are the tuple histories with the zero outgoing
assignment, through `UVNativeTupleHistory.assign`. -/
@[expose] noncomputable def uvFieldHistoryTupleEquiv (T : RGTorusShape) (k : ℕ) :
    UVNativeFieldHistory T k ≃ Σ P : Fin (k+1) → TorusFirstTreesInput T J[T],
      UVNativeTupleHistory P where
  toFun h := ⟨h.val.1, uvFieldHistoryTree h⟩
  invFun a := uvFieldHistoryOfTree a.2
  left_inv h := by
    obtain ⟨⟨P, c, S, hist, u⟩, hu⟩ := h
    have hu' : u = fun _ => 0 := hu
    subst hu'
    rfl
  right_inv _ := rfl

theorem uvFieldHistoryTupleEquiv_degree {T : RGTorusShape} {k : ℕ} (h : UVNativeFieldHistory T k) :
    (uvFieldHistoryTupleEquiv T k h).2.degree = physicalT3OuterEmittedDegree h.val := rfl

theorem uvFieldHistoryOfTree_degree {T : RGTorusShape} {k : ℕ}
    {P : Fin (k+1) → TorusFirstTreesInput T J[T]} (t : UVNativeTupleHistory P) :
    physicalT3OuterEmittedDegree (uvFieldHistoryOfTree t).val = t.degree := rfl

/-- The displacement of the root leg from the pinned root: the matched lift of the site that
emits into the leg assigned to the root slot `0`, measured from the root. A degree mismatch has no
root leg. -/
@[expose] noncomputable def uvSectionRootLegDisplacement (T : RGTorusShape) (root : HexCoord)
    {k d : ℕ} (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) : ℝ :=
  if e : d = physicalT3OuterEmittedDegree h.val then
    ∑ s : Fin (physicalT3OuterEmittedDegree h.val),
      if (σ (Fin.cast e.symm s)).val = 0 then
        momentumNorm (rgIntegerDisplacement
          (uvSectionOwners T root (rgBerezinCoordinateIndex T
            (physicalT3OuterEmittingLabel h.val s).1) - root))
      else 0
  else 0

theorem uvSectionRootLegDisplacement_nonneg (T : RGTorusShape) (root : HexCoord)
    {k d : ℕ} (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) :
    0 ≤ uvSectionRootLegDisplacement T root σ h := by
  unfold uvSectionRootLegDisplacement
  split_ifs
  · exact Finset.sum_nonneg fun s _ => by
      split_ifs
      · exact momentumNorm_nonneg _
      · exact le_rfl
  · exact le_rfl

/-- The total length of a native field history at the slot assignment `σ`: the internal lengths of
the registered primitives, the shortest selected tree lines, the displacement of the root leg and
the margin one. A history with a primitive outside the registered size domain has no length. -/
@[expose] noncomputable def uvSectionFieldLength {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) : Option ℝ :=
  let L (i : Fin (k+1)) := PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T])
    (h.val.1 i)
  if ∀ i, (L i).isSome then
    some ((∑ i, (L i).getD 0) + (uvFieldHistoryTree h).selectedLength +
      uvSectionRootLegDisplacement T root σ h + 1)
  else none

/-- On a history whose primitives are all small patterns, the total length is the internal
lengths of their planar lifts, the shortest selected lines, the root-leg displacement and one. -/
theorem uvSectionFieldLength_eq_of_regular {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (hq : ∀ i, h.val.1 i = .inl (q i).val) :
    uvSectionFieldLength D hT root σ h =
      some ((∑ i, vacuumInputConnectingLength (.inl (D.planarLift T hT (q i).val (q i).property))) +
        (uvFieldHistoryTree h).selectedLength + uvSectionRootLegDisplacement T root σ h + 1) := by
  have hL (i : Fin (k+1)) : PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T])
      (h.val.1 i) = some (vacuumInputConnectingLength
        (.inl (D.planarLift T hT (q i).val (q i).property))) := by
    rw [hq i]
    exact dite_eq_left (q i).property
  have hs : ∀ i : Fin (k+1), (PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T])
      (h.val.1 i)).isSome := fun i => by simp only [hL i, Option.isSome_some]
  unfold uvSectionFieldLength
  dsimp only
  simp only [hs, implies_true, ↓reduceIte]
  simp only [hL, Option.getD_some]

/-- The carrier transport of the length: on the regular tuple carrier the total length is the
`regularLength` of the tuple history plus the root-leg displacement and the margin one. -/
theorem uvSectionFieldLength_eq_regularLength {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (t : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T]))) :
    uvSectionFieldLength D hT root σ (uvFieldHistoryOfTree t) =
      some (t.regularLength D hT q + uvSectionRootLegDisplacement T root σ (uvFieldHistoryOfTree t)
        + 1) := by
  rw [uvSectionFieldLength_eq_of_regular D hT root σ (uvFieldHistoryOfTree t) q (fun _ => rfl)]
  rfl

/-- A history with a primitive outside the registered size domain has no length. -/
theorem uvSectionFieldLength_eq_none {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) {i : Fin (k+1)} {P : _}
    (hi : h.val.1 i = .inl P) (hP : D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ)) :
    uvSectionFieldLength D hT root σ h = none := by
  have hnone : PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i) =
      none := by
    rw [hi]
    exact dif_neg (not_lt.mpr hP)
  have hns : ¬ ∀ i : Fin (k+1), (PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT
      (J := J[T]) (h.val.1 i)).isSome := fun hall => by
    have := hall i
    rw [hnone] at this
    exact absurd this (by simp)
  unfold uvSectionFieldLength
  dsimp only
  simp only [hns, ↓reduceIte]

theorem uvNativeUnaryPrimitiveLength_getD_nonneg {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J) :
    0 ≤ (PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT p).getD 0 := by
  rcases p with P | e
  · simp only [PhysicalT3Successor.uvNativeUnaryPrimitiveLength]
    split_ifs
    · exact vacuumInputConnectingLength_nonneg _
    · exact le_rfl
  · exact momentumNorm_nonneg _

/-- The total length is at least the margin one whenever it is defined. -/
theorem uvSectionFieldLength_ge_one {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) {L : ℝ}
    (hL : uvSectionFieldLength D hT root σ h = some L) : 1 ≤ L := by
  unfold uvSectionFieldLength at hL
  dsimp only at hL
  split_ifs at hL with hs
  · obtain rfl := Option.some.inj hL
    have h1 : 0 ≤ ∑ i, (PhysicalT3Successor.uvNativeUnaryPrimitiveLength D hT (J := J[T])
        (h.val.1 i)).getD 0 :=
      Finset.sum_nonneg fun i _ => uvNativeUnaryPrimitiveLength_getD_nonneg D hT _
    have h2 : 0 ≤ (uvFieldHistoryTree h).selectedLength :=
      Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    have h3 := uvSectionRootLegDisplacement_nonneg T root σ h
    linarith

end TiltedIsing.Impl.RG.Packet3
