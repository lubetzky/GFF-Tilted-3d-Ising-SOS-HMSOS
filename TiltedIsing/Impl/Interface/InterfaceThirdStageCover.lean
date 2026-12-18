-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFaceTiles
public import TiltedIsing.Impl.Sos.StackCoverIncidence

/-! # The row and dot cover of a third-stage footprint

See the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`] (proof of `prop:interface-mixed-envelopes`): the third-stage
footprint `F_δ` of a vertical defect with support `D_δ` is the set of faces of the reference `φ`
over the two-square neighborhood `N` of `D_δ`; "The lifted collar
selects at most `25|D|` dot orbits and at most two positive edge orbits per dot. Each assigned
footprint is read on `φ`, and its complete stacks project to straight rows."

We prove this cover for the full preimage `N` of a finite set `Sl` of slots on the vertical
transverse torus: `thirdStagePieces φ Sl` is a finite set of `StackCoverPiece`s, at most `3|Sl|`
of them (a dot and two walls per slot), whose projected tiles are exactly the quotient tiles of
the faces of `φ` over `N`; every row lies in the reference and projects injectively; and every
quotient tile lies in at most one piece.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The slots: the vertical-direction transverse torus `(ℤ/n)²`. -/
abbrev VSlot (n Θ₁ Θ₂ : ℕ+) := AxisSquareTorus n Θ₁ Θ₂ 2

/-- A fixed planar representative of a slot. -/
def slotRep (s : VSlot n Θ₁ Θ₂) : Square := sosStackCoverAxisRepresentative s

theorem mk_slotRep (s : VSlot n Θ₁ Θ₂) :
    (QuotientAddGroup.mk (slotRep s) : VSlot n Θ₁ Θ₂) = s :=
  Classical.choose_spec (Quotient.exists_rep s)

/-- The wall direction of a nonzero piece kind. -/
def kindWall (k : Fin 3) : Fin 2 := if k = 2 then 1 else 0

/-- The face normal carried by a piece kind: kind `0` is the dot, kinds `1, 2` are the walls. -/
def thirdKindNormal (k : Fin 3) : Fin 3 := if k = 0 then 2 else verticalWallNormal (kindWall k)

theorem thirdKindNormal_injective : Function.Injective thirdKindNormal := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp_all [thirdKindNormal, kindWall, verticalWallNormal]

/-- The planar piece of a slot and kind: the dot over the representative column, or the complete
vertical wall over the edge from the representative column. -/
def thirdPieceOf (σ : Cube → Bool) (i : VSlot n Θ₁ Θ₂ × Fin 3) : StackCoverPiece :=
  if i.2 = 0 then .inl (verticalDotEdge σ (slotRep i.1))
  else .inr (verticalWallRow σ (slotRep i.1) (kindWall i.2))

/-- Validity of a piece index: the slot lies in `Sl`, and a wall's far column does too. -/
def ThirdValid (Sl : Finset (VSlot n Θ₁ Θ₂)) (i : VSlot n Θ₁ Θ₂ × Fin 3) : Prop :=
  i.1 ∈ Sl ∧ (i.2 = 0 ∨
    (QuotientAddGroup.mk (verticalNeighbor (slotRep i.1) (kindWall i.2)) : VSlot n Θ₁ Θ₂) ∈ Sl)

/-- The planar region over a slot set: the full preimage. -/
def thirdSlotRegion (Sl : Finset (VSlot n Θ₁ Θ₂)) : Set Square :=
  {x | (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈ Sl}

/-- The row and dot cover of the footprint over the slot set `Sl`. -/
def thirdStagePieces (σ : Cube → Bool) (Sl : Finset (VSlot n Θ₁ Θ₂)) : Finset StackCoverPiece :=
  ((Sl ×ˢ (Finset.univ : Finset (Fin 3))).filter (ThirdValid Sl)).image (thirdPieceOf σ)

theorem mem_thirdStagePieces_iff (σ : Cube → Bool) (Sl : Finset (VSlot n Θ₁ Θ₂))
    (p : StackCoverPiece) :
    p ∈ thirdStagePieces σ Sl ↔ ∃ i, ThirdValid Sl i ∧ thirdPieceOf σ i = p := by
  unfold thirdStagePieces
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, ⟨-, hv⟩, rfl⟩
    exact ⟨i, hv, rfl⟩
  · rintro ⟨i, hv, rfl⟩
    exact ⟨i, ⟨hv.1, hv⟩, rfl⟩

/-- At most a dot and two walls per slot. -/
theorem thirdStagePieces_card_le (σ : Cube → Bool) (Sl : Finset (VSlot n Θ₁ Θ₂)) :
    (thirdStagePieces σ Sl).card ≤ 3 * Sl.card := by
  unfold thirdStagePieces
  calc _ ≤ ((Sl ×ˢ (Finset.univ : Finset (Fin 3))).filter (ThirdValid Sl)).card :=
        Finset.card_image_le
    _ ≤ (Sl ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_filter_le _ _
    _ = 3 * Sl.card := by simp [Finset.card_product, mul_comm]

section Geometry

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂}

theorem axisPlanePoint_two (c : Cube) : axisPlanePoint 2 c = (c.1, c.2.1) := rfl

/-- Every tile of a valid piece is the tile of a reference face over the region, with the
representative column and the normal of the piece kind. -/
theorem thirdPiece_tile_face (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {i : VSlot n Θ₁ Θ₂ × Fin 3} (hi : ThirdValid Sl i)
    {t : PeriodicTile n Θ₁ Θ₂} (ht : t ∈ projectedPieceTiles n Θ₁ Θ₂ (thirdPieceOf φ.1 i)) :
    ∃ q ∈ axisReferenceFootprint 2 φ.1 (thirdSlotRegion Sl),
      faceTile n Θ₁ Θ₂ q = t ∧ axisPlanePoint 2 q.1.1 = slotRep i.1 ∧
        q.1.2 = thirdKindNormal i.2 := by
  set x := slotRep i.1 with hx
  have hxN : x ∈ thirdSlotRegion Sl := by
    change (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) ∈ Sl
    rw [hx, mk_slotRep]; exact hi.1
  by_cases hk : i.2 = 0
  · have hp : thirdPieceOf φ.1 i = .inl (verticalDotEdge φ.1 x) := by
      simp [thirdPieceOf, hk, hx]
    rw [hp] at ht
    simp only [projectedPieceTiles, Finset.mem_singleton] at ht
    have hdot := (isSurfacePlaquette_dot_iff hG x (TiltedIsing.columnHeight φ.1 x - 1)).mpr rfl
    refine ⟨(((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1), 2), true), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_,
      ?_, ?_⟩
    · change φ.1 _ ≠ φ.1 _
      rw [hdot.1, hdot.2]; decide
    · exact hdot.1
    · exact hxN
    · simpa [axisPlanePoint_two, TiltedIsing.unitVec] using hxN
    · rw [ht]; rfl
    · rfl
    · simp [thirdKindNormal, hk]
  · have hp : thirdPieceOf φ.1 i = .inr (verticalWallRow φ.1 x (kindWall i.2)) := by
      simp [thirdPieceOf, hk, hx]
    rw [hp] at ht
    simp only [projectedPieceTiles, Finset.mem_image] at ht
    obtain ⟨e, he, rfl⟩ := ht
    obtain ⟨k, hkr, rfl⟩ := Finset.mem_image.mp he
    have hface := verticalWallRow_face hG hφ x (kindWall i.2) k (Finset.mem_range.mp hkr)
    have hfar : (QuotientAddGroup.mk (verticalNeighbor x (kindWall i.2)) : VSlot n Θ₁ Θ₂) ∈ Sl :=
      hi.2.resolve_left hk
    refine ⟨(((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - k),
      verticalWallNormal (kindWall i.2)), true), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
    · change φ.1 _ ≠ φ.1 _
      rw [hface.1, hface.2]; decide
    · exact hface.1
    · exact hxN
    · have := unitVec_verticalWallNormal x (TiltedIsing.columnHeight φ.1 x - 1 - k)
        (kindWall i.2)
      change axisPlanePoint 2 ((x.1, x.2, TiltedIsing.columnHeight φ.1 x - 1 - k) +
        TiltedIsing.unitVec (verticalWallNormal (kindWall i.2))) ∈ _
      rw [this]
      exact hfar
    · rw [verticalWallRow_tile]; rfl
    · rfl
    · simp [thirdKindNormal, hk]

/-- The piece kind of a wall in direction `w`. -/
def wallKind (w : Fin 2) : Fin 3 := if w = 0 then 1 else 2

theorem kindWall_wallKind (w : Fin 2) : kindWall (wallKind w) = w := by
  fin_cases w <;> simp [wallKind, kindWall]

theorem wallKind_ne_zero (w : Fin 2) : wallKind w ≠ 0 := by
  fin_cases w <;> simp [wallKind]

theorem normal_cases (j : Fin 3) : j = 2 ∨ ∃ w : Fin 2, j = verticalWallNormal w := by
  fin_cases j
  · exact Or.inr ⟨0, by simp [verticalWallNormal]⟩
  · exact Or.inr ⟨1, by simp [verticalWallNormal]⟩
  · exact Or.inl rfl

/-- Every reference face over the region lies on a valid piece. -/
theorem face_mem_thirdPiece (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {q : OrientedReferenceFace}
    (hq : q ∈ axisReferenceFootprint 2 φ.1 (thirdSlotRegion Sl)) :
    ∃ i, ThirdValid Sl i ∧
      faceTile n Θ₁ Θ₂ q ∈ projectedPieceTiles n Θ₁ Θ₂ (thirdPieceOf φ.1 i) := by
  obtain ⟨hqref, hq1, hq2⟩ := hq
  obtain ⟨hside, hplq⟩ := orientedReferenceFace_positive_of_monotone φ.1 hφ q hqref
  rcases q with ⟨⟨c, j⟩, side⟩
  simp only at hside hplq hq1 hq2
  subst hside
  set x : Square := (c.1, c.2.1) with hx
  set s : VSlot n Θ₁ Θ₂ := QuotientAddGroup.mk x with hs
  have hsSl : s ∈ Sl := hq1
  set r := slotRep s with hr
  have hrx : (QuotientAddGroup.mk x : VSlot n Θ₁ Θ₂) = QuotientAddGroup.mk r := by
    rw [hr, mk_slotRep]
  have hxr : x - r ∈ (axisPeriodMap n Θ₁ Θ₂ 2).range := QuotientAddGroup.eq_iff_sub_mem.mp hrx
  obtain ⟨γ, hγ, hγeq⟩ := exists_physicalPeriod_of_mem_range hxr
  have hγ1 : γ.1 = c.1 - r.1 := by
    have := congrArg Prod.fst hγeq; simpa [hx] using this
  have hγ2 : γ.2.1 = c.2.1 - r.2 := by
    have := congrArg Prod.snd hγeq; simpa [hx] using this
  have hqref' : (((c + -γ), j), true) ∈ orientedReferenceFaces φ.1 := by
    have := mem_orientedReferenceFaces_translate hφ hqref (γ := -γ)
      ((physicalLattice n Θ₁ Θ₂).neg_mem hγ)
    simpa [sub_eq_add_neg] using this
  have hplq' := (orientedReferenceFace_positive_of_monotone φ.1 hφ _ hqref').2
  have hc : c + -γ = (r.1, r.2, c.2.2 - γ.2.2) := by
    ext <;> simp <;> omega
  simp only [hc] at hplq'
  have htile : faceTile n Θ₁ Θ₂ ((c, j), true) = faceTile n Θ₁ Θ₂ (((c + -γ), j), true) := by
    have := faceTile_translate hφ hqref ((physicalLattice n Θ₁ Θ₂).neg_mem hγ)
    simpa [sub_eq_add_neg] using this.symm
  rcases normal_cases j with rfl | ⟨w, rfl⟩
  · -- the dot
    have hz := (isSurfacePlaquette_dot_iff hG r _).mp hplq'
    refine ⟨(s, 0), ⟨hsSl, Or.inl rfl⟩, ?_⟩
    have hp : thirdPieceOf φ.1 (s, 0) = .inl (verticalDotEdge φ.1 r) := by simp [thirdPieceOf, hr]
    rw [hp, htile]
    simp only [projectedPieceTiles, Finset.mem_singleton, faceTile, hc, hz, verticalDotEdge]
  · -- a wall
    have hfar : (QuotientAddGroup.mk (verticalNeighbor r w) : VSlot n Θ₁ Θ₂) ∈ Sl := by
      have h2 : (QuotientAddGroup.mk (verticalNeighbor x w) : VSlot n Θ₁ Θ₂) ∈ Sl := by
        have := hq2
        change axisPlanePoint 2 (c + TiltedIsing.unitVec (verticalWallNormal w)) ∈ _ at this
        have e := unitVec_verticalWallNormal x c.2.2 w
        have e' : c + TiltedIsing.unitVec (verticalWallNormal w) =
            ((verticalNeighbor x w).1, (verticalNeighbor x w).2, c.2.2) := by
          rw [← e]
        rw [e'] at this
        exact this
      have hmk : (QuotientAddGroup.mk (verticalNeighbor x w) : VSlot n Θ₁ Θ₂) =
          QuotientAddGroup.mk (verticalNeighbor r w) := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        have : verticalNeighbor x w - verticalNeighbor r w = x - r := by
          fin_cases w <;> (ext <;> simp [verticalNeighbor])
        rw [this]; exact hxr
      rw [← hmk]; exact h2
    refine ⟨(s, wallKind w), ⟨hsSl, Or.inr ?_⟩, ?_⟩
    · rw [kindWall_wallKind, ← hr]; exact hfar
    · have hp : thirdPieceOf φ.1 (s, wallKind w) = .inr (verticalWallRow φ.1 r w) := by
        simp [thirdPieceOf, wallKind_ne_zero, kindWall_wallKind, hr]
      rw [hp, htile]
      obtain ⟨k, hk, hkt⟩ := exists_verticalWallRow_tile hG hφ r (c.2.2 - γ.2.2) w hplq'
      simp only [projectedPieceTiles, Finset.mem_image]
      refine ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, ?_⟩
      rw [← hkt]
      simp only [faceTile, hc]

/-- The cover is exact: the projected tiles of the pieces are the quotient tiles of the faces of
the reference over the region. -/
theorem thirdStagePieces_tiles (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    (Sl : Finset (VSlot n Θ₁ Θ₂)) :
    faceTile n Θ₁ Θ₂ '' axisReferenceFootprint 2 φ.1 (thirdSlotRegion Sl) =
      ⋃ p ∈ thirdStagePieces φ.1 Sl, (projectedPieceTiles n Θ₁ Θ₂ p : Set _) := by
  ext t
  simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, hti⟩ := face_mem_thirdPiece hφ hG hq
    exact ⟨_, (mem_thirdStagePieces_iff _ _ _).mpr ⟨i, hi, rfl⟩, hti⟩
  · rintro ⟨p, hp, ht⟩
    obtain ⟨i, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
    obtain ⟨q, hq, hqt, -⟩ := thirdPiece_tile_face hφ hG hi ht
    exact ⟨q, hq, hqt⟩

/-- Every quotient tile lies in at most one piece of the cover. -/
theorem thirdStagePieces_tile_unique (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {t : PeriodicTile n Θ₁ Θ₂} {p p' : StackCoverPiece}
    (hp : p ∈ thirdStagePieces φ.1 Sl) (hp' : p' ∈ thirdStagePieces φ.1 Sl)
    (ht : t ∈ projectedPieceTiles n Θ₁ Θ₂ p) (ht' : t ∈ projectedPieceTiles n Θ₁ Θ₂ p') :
    p = p' := by
  obtain ⟨i, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
  obtain ⟨i', hi', rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp'
  obtain ⟨q, hq, hqt, hqx, hqn⟩ := thirdPiece_tile_face hφ hG hi ht
  obtain ⟨q', hq', hqt', hqx', hqn'⟩ := thirdPiece_tile_face hφ hG hi' ht'
  obtain ⟨γ, hγ, hqc, hqj⟩ := (faceTile_eq_iff hφ hq.1 hq'.1).mp (hqt.trans hqt'.symm)
  have hk : i.2 = i'.2 := thirdKindNormal_injective (hqn.symm.trans (hqj.trans hqn'))
  have hs : i.1 = i'.1 := by
    have hxr : slotRep i.1 - slotRep i'.1 ∈ (axisPeriodMap n Θ₁ Θ₂ 2).range := by
      have : slotRep i.1 - slotRep i'.1 = (γ.1, γ.2.1) := by
        rw [← hqx, ← hqx', hqc]
        ext <;> simp [axisPlanePoint_two]
      rw [this]
      exact physicalLattice_horizontal_mem_range hγ
    have := QuotientAddGroup.eq_iff_sub_mem.mpr hxr
    rwa [mk_slotRep, mk_slotRep] at this
  have : i = i' := Prod.ext hs hk
  rw [this]

/-- The rows of the cover lie in the reference and project injectively; the pieces' tiles are
reference lozenges. -/
theorem thirdStagePieces_rows (hφ : IsMonotoneSurface φ.1) (hG : IsGraphConfiguration φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {p : StackCoverPiece} (hp : p ∈ thirdStagePieces φ.1 Sl)
    {J : StraightRow} (hJ : p = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  obtain ⟨i, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
  by_cases hk : i.2 = 0
  · simp [thirdPieceOf, hk] at hJ
  · have : thirdPieceOf φ.1 i = .inr (verticalWallRow φ.1 (slotRep i.1) (kindWall i.2)) := by
      simp [thirdPieceOf, hk]
    rw [this] at hJ
    cases hJ
    exact ⟨verticalWallRow_subset hG hφ _ _, verticalWallRow_injective φ hφ hG _ _⟩

/-- Singleton pieces are reference lozenges. -/
theorem thirdStagePieces_singletons (hG : IsGraphConfiguration φ.1)
    {Sl : Finset (VSlot n Θ₁ Θ₂)} {p : StackCoverPiece} (hp : p ∈ thirdStagePieces φ.1 Sl)
    {e : HexVertex × HexVertex} (he : p = .inl e) : e ∈ surfacePlaquetteImage φ.1 := by
  obtain ⟨i, hi, rfl⟩ := (mem_thirdStagePieces_iff _ _ _).mp hp
  by_cases hk : i.2 = 0
  · have : thirdPieceOf φ.1 i = .inl (verticalDotEdge φ.1 (slotRep i.1)) := by
      simp [thirdPieceOf, hk]
    rw [this] at he
    cases he
    exact verticalDotEdge_mem hG _
  · simp [thirdPieceOf, hk] at he

end Geometry

end
end TiltedIsing.Impl.Interface
end
