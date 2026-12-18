-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InnerStackIntersection
public import TiltedIsing.Impl.Interface.HistoryFootprint

import TiltedIsing.Impl.Lozenge.FootprintBase

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

private theorem sosStackCover_mem_nbhd2_exists_dist {D : Set Square} {v : Square}
    (hD : D.Nonempty) (hv : v ∈ nbhd2 D) :
    ∃ x ∈ D, sqStarDist v x ≤ 2 := by
  change sInf ((fun y => (sqStarDist v y : WithTop ℕ)) '' D) ≤ 2 at hv
  obtain ⟨x, hx, hmin⟩ := csInf_mem (hD.image fun y => (sqStarDist v y : WithTop ℕ))
  refine ⟨x, hx, ?_⟩
  rw [← hmin] at hv
  exact WithTop.coe_le_coe.mp hv

private theorem sosStackCover_dist_le_two_mem_block (v x : Square)
    (h : sqStarDist v x ≤ 2) : x ∈ footprintSquareBlock v := by
  have hsup : max (Int.natAbs (v.1 - x.1)) (Int.natAbs (v.2 - x.2)) ≤ 2 := by
    simpa [sqStarDist_eq_supDist] using h
  have hx₁ : Int.natAbs (v.1 - x.1) ≤ 2 := le_trans (le_max_left _ _) hsup
  have hx₂ : Int.natAbs (v.2 - x.2) ≤ 2 := le_trans (le_max_right _ _) hsup
  have hs₁ : (v.1 - x.1) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.1 - x.1) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₁
    have h := (Int.natAbs_le_iff_sq_le).mp hNat
    simpa using h
  have hs₂ : (v.2 - x.2) ^ 2 ≤ 4 := by
    have hNat : Int.natAbs (v.2 - x.2) ≤ Int.natAbs (2 : ℤ) := by simpa using hx₂
    have h := (Int.natAbs_le_iff_sq_le).mp hNat
    simpa using h
  simp only [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]
  constructor <;> constructor <;> nlinarith

/-- The defects whose actual direction-i dot-and-wall footprint contains a fixed reference face.
For quotient supports this is finite because the family is a finset. -/
noncomputable def axisDefectFootprintOverlapFamily {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (q : Interface.OrientedReferenceFace) : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ) := by
  classical
  exact F.filter fun d => q ∈ Interface.axisReferenceFootprint i φ
    (nbhd2 (axisSupportLift i d.support))

/-- Quotient version of the 5-by-5 block argument for footprint overlap: separated
nonempty axis defects with a common face in their radius-two lifted neighborhood inject into the
image of the twenty-five-square block on the axis quotient. This is the finite-carrier step used
when transferring `footprintOverlap_blockCount` to history defect families
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem axisDefectFootprint_blockCount {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty)
    (q : Interface.OrientedReferenceFace) :
    (axisDefectFootprintOverlapFamily F q).card ≤ 25 := by
  classical
  let A := axisDefectFootprintOverlapFamily F q
  let v := axisPlanePoint i q.1.1
  let blockQ := (footprintSquareBlock v).image
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i)
  have hliftNonempty (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (hd : d ∈ F) :
      (axisSupportLift i d.support).Nonempty := by
    obtain ⟨r, hr⟩ := hFne d hd
    obtain ⟨x, hx⟩ := Quotient.exists_rep r
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
    simpa only [hx] using hr
  have hfaceNear (d : ↥A) :
      v ∈ nbhd2 (axisSupportLift i d.val.support) := by
    have hmem : q ∈ Interface.axisReferenceFootprint i φ
        (nbhd2 (axisSupportLift i d.val.support)) :=
      (Finset.mem_filter.mp d.property).2
    exact hmem.2.1
  have hxExists (d : ↥A) :
      ∃ x ∈ axisSupportLift i d.val.support, sqStarDist v x ≤ 2 := by
    apply sosStackCover_mem_nbhd2_exists_dist
    · exact hliftNonempty d.val (Finset.mem_filter.mp d.property).1
    · exact hfaceNear d
  let xLift (d : ↥A) : Square := Classical.choose (hxExists d)
  have hxLift (d : ↥A) :
      xLift d ∈ axisSupportLift i d.val.support ∧ sqStarDist v (xLift d) ≤ 2 :=
    Classical.choose_spec (hxExists d)
  let f : ↥A → {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} := fun d =>
    ⟨QuotientAddGroup.mk (xLift d), Finset.mem_image.mpr
      ⟨xLift d, sosStackCover_dist_le_two_mem_block v (xLift d) (hxLift d).2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hclass :
        (QuotientAddGroup.mk (xLift a) : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk (xLift b) := congrArg Subtype.val hab
    have hfalse := hF a.val (Finset.mem_filter.mp a.property).1
      b.val (Finset.mem_filter.mp b.property).1 hne
      (QuotientAddGroup.mk (xLift a)) (hxLift a).1
      (QuotientAddGroup.mk (xLift b)) (hxLift b).1 (Or.inl hclass)
    exact False.elim hfalse
  have hcard : Fintype.card ↥A ≤ Fintype.card {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} :=
    Fintype.card_le_of_injective f hf
  calc
    A.card = Fintype.card ↥A := by simp [A]
    _ ≤ Fintype.card {r : AxisSquareTorus n Θ₁ Θ₂ i // r ∈ blockQ} := hcard
    _ = blockQ.card := by simp [blockQ]
    _ ≤ (footprintSquareBlock v).card := Finset.card_image_le
    _ = 25 := footprintSquareBlock_card v

/-- The outer quotient defects of a canonical history obey the transferred 25-footprint
bound (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosHistoryOuterFootprint_blockCount {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (q : Interface.OrientedReferenceFace) :
    (axisDefectFootprintOverlapFamily h.outerDefects q).card ≤ 25 :=
  axisDefectFootprint_blockCount h.outerDefects h.outerSeparated h.outerSupportsNonempty q

/-- The inner quotient defects of a canonical history obey the same 25-footprint bound on the
intermediate reference (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosHistoryInnerFootprint_blockCount {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (q : Interface.OrientedReferenceFace) :
    (axisDefectFootprintOverlapFamily h.innerDefects q).card ≤ 25 :=
  axisDefectFootprint_blockCount h.innerDefects h.innerSeparated h.innerSupportsNonempty q

/-!
## Quotient footprint overlap bound

```lean
theorem axisDefectFootprint_blockCount {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty)
    (q : Interface.OrientedReferenceFace) :
    (axisDefectFootprintOverlapFamily F q).card ≤ 25
```

* The finite family of actual axis defects is `F`.
* Pairwise disjointness and non-star-adjacency on its direction-specific quotient are `hF`.
* Nonempty quotient supports are `hFne`.
* A fixed oriented reference face is `q`.
* The conclusion bounds by 25 those actual defect footprints containing `q`; the injection
  sends each such defect to the quotient image of the 5-by-5 block around the projected face.

The canonical-history specializations are `sosHistoryOuterFootprint_blockCount` and
`sosHistoryInnerFootprint_blockCount`, using the actual outer and inner defect families.
These bounds do not count the component-restricted singleton and straight-row pieces of a
constructed stack cover.
-/

/-!
# Finite-family transfer for the SOS stack cover

The source multiplicity argument in the proof of Lemma 3.20 [`lem:sos-stack-cover`], first bounds the
number of outer footprints and inner footprints containing a fixed tile by 25, and uses the
disjointness of pieces within one footprint. This module records that finite counting step
separately from the geometric construction of those pieces.
-/

/-- Finite two-family data for the last multiplicity step of the carried stack cover.
`footprint` is the tile set carried by each member of either family, while `piece` assigns each
piece occurrence to one member. The local uniqueness field says that a tile occurs in at most
one piece for each fixed member. These are the finite-cover hypotheses used in the transfer
argument in the proof of Lemma 3.20 [`lem:sos-stack-cover`]. -/
structure SosStackCoverIncidence (Tile Outer Inner Piece : Type*)
    [Fintype Outer] [Fintype Inner] [Fintype Piece] [DecidableEq Tile] where
  outerFootprint : Outer → Finset Tile
  innerFootprint : Inner → Finset Tile
  owner : Piece → Outer ⊕ Inner
  piece : Piece → Finset Tile
  piece_subset : ∀ i, piece i ⊆ Sum.elim outerFootprint innerFootprint (owner i)
  owner_unique : ∀ i j, owner i = owner j → ∀ t, t ∈ piece i → t ∈ piece j → i = j

/-- The actual defects carried by the canonical two-step history. -/
abbrev SosHistoryFootprintDefect {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone) :=
  Interface.HistoryDefect h

/-- The finite defect members of one canonical overlap-graph component. -/
noncomputable def sosHistoryComponentMembers {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Finset (SosHistoryFootprintDefect h) := by
  classical
  exact Finset.univ.filter fun d => d ∈ C.supp

/-- The carried component footprint is the union of its assigned defect footprints. This uses
the canonical `historyFootprint` and its actual graph connected components (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCover_componentFootprint_eq_union {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C =
      ⋃ d ∈ sosHistoryComponentMembers h C, Interface.historyAssignedFootprint h d := by
  classical
  ext q
  simp [Interface.historyFootprint, sosHistoryComponentMembers]

/-- The source's local `75 |D|` bounds sum over defect members to give a linear bound in
the total excess, once each member's defect support is bounded by its excess
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). This finite-family form is independent of how the
geometric pieces are constructed. -/
theorem sosStackCover_countTransfer {Defect Piece : Type*} [Fintype Defect] [Fintype Piece]
    [DecidableEq Defect] [DecidableEq Piece] (owner : Piece → Defect)
    (supportSize excess : Defect → ℕ)
    (hpieces : ∀ d, (Finset.univ.filter fun i => owner i = d).card ≤ 75 * supportSize d)
    (hsupport : ∀ d, supportSize d ≤ excess d) :
    Fintype.card Piece ≤ 75 * ∑ d, excess d := by
  classical
  have hcard : Fintype.card Piece =
      ∑ d : Defect, (Finset.univ.filter fun i : Piece => owner i = d).card := by
    calc
      Fintype.card Piece = ∑ i : Piece, 1 := Fintype.card_eq_sum_ones
      _ = ∑ i : Piece, ∑ d : Defect, if owner i = d then 1 else 0 := by
        congr 1
        funext i
        simp
      _ = ∑ d : Defect, ∑ i : Piece, if owner i = d then 1 else 0 := Finset.sum_comm
      _ = ∑ d : Defect, (Finset.univ.filter fun i : Piece => owner i = d).card := by
        congr 1
        funext d
        simp
  calc
    Fintype.card Piece =
        ∑ d : Defect, (Finset.univ.filter fun i : Piece => owner i = d).card := hcard
    _ ≤ ∑ d : Defect, 75 * supportSize d := Finset.sum_le_sum fun d _ => hpieces d
    _ = 75 * ∑ d : Defect, supportSize d := by rw [Finset.mul_sum]
    _ ≤ 75 * ∑ d : Defect, excess d := Nat.mul_le_mul_left 75 (Finset.sum_le_sum fun d _ => hsupport d)

/-- If a tile lies in at most 25 outer footprints and at most 25 inner footprints, then it lies
in at most 50 piece occurrences, provided pieces assigned to one footprint do not overlap on a
tile (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). This is the cover-wide multiplicity transfer; the
separate footprint lemmas supply its two 25 bounds. -/
theorem sosStackCover_multiplicityTransfer
    {Tile Outer Inner Piece : Type*} [Fintype Outer] [Fintype Inner] [Fintype Piece]
    [DecidableEq Tile] (A : SosStackCoverIncidence Tile Outer Inner Piece)
    (hout : ∀ t, (Finset.univ.filter fun i => t ∈ A.outerFootprint i).card ≤ 25)
    (hin : ∀ t, (Finset.univ.filter fun i => t ∈ A.innerFootprint i).card ≤ 25)
    (t : Tile) :
    (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50 := by
  classical
  let outerAt : Finset Outer := Finset.univ.filter fun i => t ∈ A.outerFootprint i
  let innerAt : Finset Inner := Finset.univ.filter fun i => t ∈ A.innerFootprint i
  let ownersAt : Finset (Outer ⊕ Inner) :=
    outerAt.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      innerAt.map ⟨Sum.inr, Sum.inr_injective⟩
  let piecesAt : Finset Piece := Finset.univ.filter fun i => t ∈ A.piece i
  have hpieceOwner (i : Piece) (hi : i ∈ piecesAt) : A.owner i ∈ ownersAt := by
    have hit : t ∈ A.piece i := (Finset.mem_filter.mp hi).2
    have hsub := A.piece_subset i hit
    cases howner : A.owner i with
    | inl a =>
        rw [howner, Sum.elim_inl] at hsub
        have ha : a ∈ outerAt := by
          simp only [outerAt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsub
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
    | inr b =>
        rw [howner, Sum.elim_inr] at hsub
        have hb : b ∈ innerAt := by
          simp only [innerAt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsub
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
  have hinj : Set.InjOn A.owner piecesAt := by
    intro i hi j hj hij
    apply A.owner_unique i j hij t
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
  have hcard : piecesAt.card ≤ ownersAt.card :=
    Finset.card_le_card_of_injOn A.owner hpieceOwner hinj
  have howners : ownersAt.card = outerAt.card + innerAt.card := by
    have hd : Disjoint
        (outerAt.map ⟨Sum.inl, Sum.inl_injective⟩)
        (innerAt.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro d hdOuter hdInner
      rcases Finset.mem_map.mp hdOuter with ⟨a, _, h⟩
      rcases Finset.mem_map.mp hdInner with ⟨b, _, h'⟩
      cases h'.trans h.symm
    rw [Finset.card_union_of_disjoint hd]
    simp
  have houtAt : outerAt.card ≤ 25 := by simpa [outerAt] using hout t
  have hinAt : innerAt.card ≤ 25 := by simpa [innerAt] using hin t
  calc
    (Finset.univ.filter fun i => t ∈ A.piece i).card = piecesAt.card := rfl
    _ ≤ ownersAt.card := hcard
    _ = outerAt.card + innerAt.card := howners
    _ ≤ 25 + 25 := Nat.add_le_add houtAt hinAt
    _ = 50 := by norm_num

/-- Conditional aggregation of the two estimates used in the proof of Lemma 3.20 [`lem:sos-stack-cover`]. A geometric cover decomposition supplies at most
75 pieces per defect square, the excess estimate charges two units of energy per defect square,
and the two overlap bounds give at most 25 footprints of each type through any tile. -/
theorem sosStackCover_coverCountMultiplicity_of_localBounds
    {Tile Outer Inner Piece : Type*} [Fintype Outer] [Fintype Inner] [Fintype Piece]
    [DecidableEq Tile] [DecidableEq Outer] [DecidableEq Inner] [DecidableEq Piece]
    (A : SosStackCoverIncidence Tile Outer Inner Piece)
    (supportSize : Outer ⊕ Inner → ℕ) (defectExcess : Outer ⊕ Inner → ℝ)
    (E : ℝ)
    (hpieceCount : ∀ d : Outer ⊕ Inner,
      (Finset.univ.filter fun i : Piece => A.owner i = d).card ≤ 75 * supportSize d)
    (hsupportEnergy : ∀ d : Outer ⊕ Inner,
      2 * (supportSize d : ℝ) ≤ defectExcess d)
    (hExcessSum : (∑ d : Outer ⊕ Inner, defectExcess d) = E)
    (hout : ∀ t, (Finset.univ.filter fun i => t ∈ A.outerFootprint i).card ≤ 25)
    (hin : ∀ t, (Finset.univ.filter fun i => t ∈ A.innerFootprint i).card ≤ 25) :
    (Fintype.card Piece : ℝ) ≤ 75 * E ∧
      ∀ t, (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50 := by
  classical
  have hcount := sosStackCover_countTransfer A.owner supportSize supportSize
    hpieceCount (fun _ => le_rfl)
  have hcountReal : (Fintype.card Piece : ℝ) ≤
      75 * ∑ d : Outer ⊕ Inner, (supportSize d : ℝ) := by
    have hcast : (Fintype.card Piece : ℝ) ≤
        ((75 * ∑ d : Outer ⊕ Inner, supportSize d : ℕ) : ℝ) := by
      exact_mod_cast hcount
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hcast
  have hsupportSum :
      (∑ d : Outer ⊕ Inner, (supportSize d : ℝ)) ≤
        ∑ d : Outer ⊕ Inner, defectExcess d := by
    apply Finset.sum_le_sum
    intro d hd
    have hd' := hsupportEnergy d
    linarith
  have htotal : (Fintype.card Piece : ℝ) ≤ 75 * E := by
    calc
      (Fintype.card Piece : ℝ) ≤
          75 * ∑ d : Outer ⊕ Inner, (supportSize d : ℝ) := hcountReal
      _ ≤ 75 * ∑ d : Outer ⊕ Inner, defectExcess d :=
        mul_le_mul_of_nonneg_left hsupportSum (by norm_num)
      _ = 75 * E := by rw [hExcessSum]
  refine ⟨htotal, ?_⟩
  intro t
  exact sosStackCover_multiplicityTransfer A hout hin t

/-!
## `sosStackCover_multiplicityTransfer`

```lean
theorem sosStackCover_multiplicityTransfer
    {Tile Outer Inner Piece : Type*} [Fintype Outer] [Fintype Inner] [Fintype Piece]
    [DecidableEq Tile] (A : SosStackCoverIncidence Tile Outer Inner Piece)
    (hout : ∀ t, (Finset.univ.filter fun i => t ∈ A.outerFootprint i).card ≤ 25)
    (hin : ∀ t, (Finset.univ.filter fun i => t ∈ A.innerFootprint i).card ≤ 25)
    (t : Tile) :
    (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50
```

* Outer and inner carried footprints: `A.outerFootprint` and `A.innerFootprint`.
* A cover-piece occurrence and its carried defect: `A.piece` and `A.owner`.
* Every piece lies in its owner's footprint: `A.piece_subset`.
* Pieces for a fixed footprint do not overlap on a tile: `A.owner_unique`.
* At most 25 outer footprints contain the tile: `hout`.
* At most 25 inner footprints contain the tile: `hin`.
* The multiplicity conclusion is the displayed bound on the filtered piece occurrences.

This is the finite-family transfer used by the source step in the proof of Lemma 3.20 [`lem:sos-stack-cover`]. It is not itself the
source node: the bridge constructing `A` from a carried history component is still required.

```text
'TiltedIsing.Impl.Sos.sosStackCover_multiplicityTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

/-!
## `sosStackCover_coverCountMultiplicity_of_localBounds`

```lean
theorem sosStackCover_coverCountMultiplicity_of_localBounds
    {Tile Outer Inner Piece : Type*} [Fintype Outer] [Fintype Inner] [Fintype Piece]
    [DecidableEq Tile] [DecidableEq Outer] [DecidableEq Inner] [DecidableEq Piece]
    (A : SosStackCoverIncidence Tile Outer Inner Piece)
    (supportSize : Outer ⊕ Inner → ℕ) (defectExcess : Outer ⊕ Inner → ℝ)
    (E : ℝ)
    (hpieceCount : ∀ d : Outer ⊕ Inner,
      (Finset.univ.filter fun i : Piece => A.owner i = d).card ≤ 75 * supportSize d)
    (hsupportEnergy : ∀ d : Outer ⊕ Inner,
      2 * (supportSize d : ℝ) ≤ defectExcess d)
    (hExcessSum : (∑ d : Outer ⊕ Inner, defectExcess d) = E)
    (hout : ∀ t, (Finset.univ.filter fun i => t ∈ A.outerFootprint i).card ≤ 25)
    (hin : ∀ t, (Finset.univ.filter fun i => t ∈ A.innerFootprint i).card ≤ 25) :
    (Fintype.card Piece : ℝ) ≤ 75 * E ∧
      ∀ t, (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50
```

* Finite outer and inner defects, pieces, and tiles: the type parameters and the finite-type
  instances.
* The two-family incidence data and disjointness within each defect footprint: `A`.
* Defect-square counts and their excesses: `supportSize` and `defectExcess`.
* Total component excess: `E` and `hExcessSum`.
* The local 75-pieces-per-defect-square estimate: `hpieceCount`.
* The two-units-per-defect-square estimate: `hsupportEnergy`.
* The 25 outer and 25 inner footprint bounds at a fixed tile: `hout` and `hin`.
* The cover-size and multiplicity conclusions: the two conjuncts.

This is an explicitly conditional counting helper. The source-node bridge must still construct
`A` from a carried history component and prove the four local bounds from the footprint
decomposition, inner-stack intersection, excess, and overlap dependencies.

```text
'TiltedIsing.Impl.Sos.sosStackCover_coverCountMultiplicity_of_localBounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

/-!
## `sosStackCover_countTransfer`

```lean
theorem sosStackCover_countTransfer {Defect Piece : Type*} [Fintype Defect] [Fintype Piece]
    [DecidableEq Defect] [DecidableEq Piece] (owner : Piece → Defect)
    (supportSize excess : Defect → ℕ)
    (hpieces : ∀ d, (Finset.univ.filter fun i => owner i = d).card ≤ 75 * supportSize d)
    (hsupport : ∀ d, supportSize d ≤ excess d) :
    Fintype.card Piece ≤ 75 * ∑ d, excess d
```

* Defect members and their piece occurrences: `Defect`, `Piece`, and `owner`.
* The local geometric piece estimate `75 |D|`: `hpieces`.
* The defect-support estimate by excess: `hsupport`.
* The total piece-count conclusion: the displayed inequality.

This proves only the finite aggregation step of the proof of Lemma 3.20 [`lem:sos-stack-cover`]. The local
geometric estimates and their identification with a carried history component remain separate.

```text
'TiltedIsing.Impl.Sos.sosStackCover_countTransfer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

/-!
## `sosStackCover_componentFootprint_eq_union`

```lean
theorem sosStackCover_componentFootprint_eq_union {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C =
      ⋃ d ∈ sosHistoryComponentMembers h C, Interface.historyAssignedFootprint h d
```

* Canonical two-step history: `h`.
* History component: `C : (historyOverlapGraph h).ConnectedComponent`.
* Its defect members: `sosHistoryComponentMembers h C`.
* Canonical component and per-defect footprints: the left and right sides.
* The union decomposition clause: the displayed equality.

This is the source union clause in the proof of Lemma 3.20 [`lem:sos-stack-cover`]. The dot/stack cardinality clauses of the full
`#footprint-decomposition` step are not included here.

```text
'TiltedIsing.Impl.Sos.sosStackCover_componentFootprint_eq_union' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end
