-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint

/-!
# Covering the quotient footprint by dots and complete straight rows

Source: the proof of Proposition 3.10 [`prop:periodic-witness`] and the footprint rule Definition 3.1 [`def:footprint`]. The radius-two
neighborhood is formed on the transverse quotient. Its lift determines the
actual reference faces, independently of representatives chosen for the cover.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set TiltedIsing.Impl.Tetris

noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- The twenty-five transverse radius-two offsets in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
def footprintOffsets : Finset HexCoord := Finset.Icc (-2, -2) (2, 2)

@[simp] theorem footprintOffsets_card : footprintOffsets.card = 25 := by
  norm_num [footprintOffsets, Finset.card_Icc_prod, Int.card_Icc]

/-- The quotient neighborhood `D‡` used by the footprint in the proof of Proposition 3.10 [`prop:periodic-witness`].
Taking images makes the definition valid also when a neighborhood wraps. -/
def periodicFootprintNeighborhood (n Θ₁ Θ₂ : ℕ+)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Finset (TransverseTorus n Θ₁ Θ₂) :=
  D.biUnion fun v => footprintOffsets.image fun t => v + QuotientAddGroup.mk t

/-- The local footprint rule uses at most twenty-five squares per support square. -/
theorem periodicFootprintNeighborhood_card_le (n Θ₁ Θ₂ : ℕ+)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (periodicFootprintNeighborhood n Θ₁ Θ₂ D).card ≤ 25 * D.card := by
  calc
    _ ≤ ∑ v ∈ D, (footprintOffsets.image (fun t => v + QuotientAddGroup.mk t) :
        Finset (TransverseTorus n Θ₁ Θ₂)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, 25 := Finset.sum_le_sum fun v hv =>
      (Finset.card_image_le).trans_eq footprintOffsets_card
    _ = _ := by simp [Nat.mul_comm]

/-- Quotient reference faces selected by the footprint rule, with the physical
first coordinate as sorting direction (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicFootprintFaces {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Set (SurfacePlaquette φ.spin) :=
  {q | QuotientAddGroup.mk (transverseProjection q.val.1) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D ∧
    match q.val.2 with
    | 0 => True
    | 1 => QuotientAddGroup.mk (sortingNeighbor (transverseProjection q.val.1) 0) ∈
        periodicFootprintNeighborhood n Θ₁ Θ₂ D
    | 2 => QuotientAddGroup.mk (sortingNeighbor (transverseProjection q.val.1) 1) ∈
        periodicFootprintNeighborhood n Θ₁ Θ₂ D}

/-- The actual footprint pattern on the quotient, the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
def periodicFootprintTiles {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Set (PeriodicTile n Θ₁ Θ₂) :=
  (fun q => projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)) ''
    periodicFootprintFaces φ D

/-- A chosen lift of a transverse square, used only to construct the cover.
The footprint itself is defined without this choice. -/
def footprintSquareLift {n Θ₁ Θ₂ : ℕ+} (v : TransverseTorus n Θ₁ Θ₂) : HexCoord :=
  (QuotientAddGroup.mk_surjective v).choose

@[simp] theorem footprintSquareLift_mk {n Θ₁ Θ₂ : ℕ+} (v : TransverseTorus n Θ₁ Θ₂) :
    QuotientAddGroup.mk (footprintSquareLift v) = v :=
  (QuotientAddGroup.mk_surjective v).choose_spec

/-- A complete wall is retained precisely when both adjacent sorting squares
belong to the footprint neighborhood (Definition 3.1 [`def:footprint`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def footprintWallActive {n Θ₁ Θ₂ : ℕ+}
    (S : Finset (TransverseTorus n Θ₁ Θ₂)) (v : TransverseTorus n Θ₁ Θ₂)
    (d : Fin 2) : Prop :=
  QuotientAddGroup.mk (sortingNeighbor (footprintSquareLift v) d) ∈ S

/-- Dots and the two possible complete stacks based at each neighborhood square.
Inactive edges have an empty row, representing the absence of a wall piece. -/
def periodicFootprintPiece {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (↥S ⊕ (↥S × Fin 2)) → StackCoverPiece
  | .inl v => .inl (surfacePlaquetteEdge φ.spin (φ.dot (footprintSquareLift v.val)))
  | .inr (v, d) => .inr
      (if footprintWallActive S v.val d then φ.wallRow (footprintSquareLift v.val) d
       else { φ.wallRow (footprintSquareLift v.val) d with length := 0 })

/-- Every reference face in a fixed sorting column belongs to its dot or one
of its two complete wall stacks (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem PeriodicFootprintReference.face_in_column {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin)
    (v : HexCoord) (hv : transverseProjection q.val.1 = v) :
    q = φ.dot v ∨ ∃ d : Fin 2, q.val.2 = (if d = 0 then 1 else 2) ∧
      surfacePlaquetteEdge φ.spin q ∈ (φ.wallRow v d).tiles := by
  rcases q with ⟨⟨⟨z, y, w⟩, i⟩, hc⟩
  change (y, w) = v at hv
  subst v
  rcases hc with ⟨ho, hf⟩
  change φ.spin (z, y, w) = true at ho
  rw [φ.graph (y, w) z] at ho
  fin_cases i
  · left
    simp [unitVec] at hf
    rw [φ.graph (y, w) (z + 1)] at hf
    have hz : z = φ.height (y, w) - 1 := by simp_all; omega
    apply Subtype.ext
    simp [PeriodicFootprintReference.dot, hz]
  · right
    refine ⟨0, rfl, ?_⟩
    simp [unitVec] at hf
    rw [φ.graph (y + 1, w) z] at hf
    have hb : φ.height (sortingNeighbor (y, w) 0) ≤ z ∧ z < φ.height (y, w) := by
      simp_all [sortingNeighbor]
    let k := (z - φ.height (sortingNeighbor (y, w) 0)).toNat
    have hk : (k : ℤ) = z - φ.height (sortingNeighbor (y, w) 0) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hb.1)
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
    · have hlen := φ.height_neighbor_le (y, w) 0
      apply Int.ofNat_lt.mp
      simp only [PeriodicFootprintReference.wallRow,
        Int.toNat_of_nonneg (sub_nonneg.mpr hlen), hk]
      omega
    · rw [φ.wallRow_tile]
      simp [surfacePlaquetteEdge, hk]
  · right
    refine ⟨1, rfl, ?_⟩
    simp [unitVec] at hf
    rw [φ.graph (y, w + 1) z] at hf
    have hb : φ.height (sortingNeighbor (y, w) 1) ≤ z ∧ z < φ.height (y, w) := by
      simp_all [sortingNeighbor]
    let k := (z - φ.height (sortingNeighbor (y, w) 1)).toNat
    have hk : (k : ℤ) = z - φ.height (sortingNeighbor (y, w) 1) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hb.1)
    apply Finset.mem_image.mpr
    refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
    · have hlen := φ.height_neighbor_le (y, w) 1
      apply Int.ofNat_lt.mp
      simp only [PeriodicFootprintReference.wallRow,
        Int.toNat_of_nonneg (sub_nonneg.mpr hlen), hk]
      omega
    · rw [φ.wallRow_tile]
      simp [surfacePlaquetteEdge, hk]

/-- The footprint selection rule depends only on the transverse class. -/
theorem periodicFootprintFaces_congr {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (q r : SurfacePlaquette φ.spin)
    (hv : (QuotientAddGroup.mk (transverseProjection q.val.1) : TransverseTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (transverseProjection r.val.1)) (hi : q.val.2 = r.val.2) :
    q ∈ periodicFootprintFaces φ D ↔ r ∈ periodicFootprintFaces φ D := by
  simp only [periodicFootprintFaces, Set.mem_setOf_eq, hi, hv]
  congr 1
  generalize r.val.2 = k
  fin_cases k <;>
    simp [sortingNeighbor, QuotientAddGroup.mk_add, hv]

/-- Every quotient reference face has a lift over the chosen representative
of its sorting square. -/
theorem PeriodicFootprintReference.face_over_lift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) :
    ∃ r : SurfacePlaquette φ.spin,
      transverseProjection r.val.1 =
        footprintSquareLift (QuotientAddGroup.mk (transverseProjection q.val.1) :
          TransverseTorus n Θ₁ Θ₂) ∧
      r.val.2 = q.val.2 ∧
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r) =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) := by
  let v : TransverseTorus n Θ₁ Θ₂ := QuotientAddGroup.mk (transverseProjection q.val.1)
  have hv : transverseProjection q.val.1 - footprintSquareLift v ∈
      transverseLattice n Θ₁ Θ₂ := by
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact (footprintSquareLift_mk v).symm
  obtain ⟨p, hp⟩ := hv
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  let r := φ.translateFace (-γ) ((physicalLattice n Θ₁ Θ₂).neg_mem hγ) q
  refine ⟨r, ?_, rfl, ?_⟩
  · change transverseProjection (q.val.1 + -γ) = _
    rw [map_add, map_neg]
    change transverseProjection q.val.1 - transversePeriods n Θ₁ Θ₂ p = _
    rw [hp]
    abel
  · apply (φ.projectFace_eq_iff r q).mpr
    exact ⟨-γ, (physicalLattice n Θ₁ Θ₂).neg_mem hγ, rfl, rfl⟩

/-- Every row piece in the local footprint cover is a reference row and has
injective quotient projection. -/
theorem periodicFootprintPiece_rows {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset (TransverseTorus n Θ₁ Θ₂))
    (i : ↥S ⊕ (↥S × Fin 2)) (J : StraightRow)
    (hi : periodicFootprintPiece φ S i = .inr J) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  cases i with
  | inl v => simp [periodicFootprintPiece] at hi
  | inr vd =>
    rcases vd with ⟨v, d⟩
    by_cases ha : footprintWallActive S v.val d
    · simp only [periodicFootprintPiece, ha, ite_true, Sum.inr.injEq] at hi
      subst J
      exact ⟨φ.wallRow_subset _ _, φ.wallRow_injective _ _⟩
    · simp only [periodicFootprintPiece, ha, ite_false, Sum.inr.injEq] at hi
      subst J
      simp [StraightRow.tiles, Set.InjOn]

/-- The local pieces cover exactly the actual quotient footprint, independently
of the chosen transverse representatives (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicFootprintPiece_cover {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintTiles φ D =
      (Finset.univ.biUnion fun i => projectedPieceTiles n Θ₁ Θ₂
        (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D) i) :
        Finset (PeriodicTile n Θ₁ Θ₂)) := by
  let S := periodicFootprintNeighborhood n Θ₁ Θ₂ D
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hi, he⟩ := φ.face_over_lift q
    have hv : (QuotientAddGroup.mk (transverseProjection r.val.1) :
        TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk (transverseProjection q.val.1) := by
      rw [hr, footprintSquareLift_mk]
    have hqr : r ∈ periodicFootprintFaces φ D :=
      (periodicFootprintFaces_congr φ D r q hv hi).mpr hq
    let v : ↥S := ⟨QuotientAddGroup.mk (transverseProjection q.val.1), hq.1⟩
    change projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈
      Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (periodicFootprintPiece φ S i))
    rw [← he]
    obtain hdot | ⟨d, hd, hrow⟩ := φ.face_in_column r (footprintSquareLift v.val) hr
    · subst r
      apply Finset.mem_biUnion.mpr
      refine ⟨Sum.inl v, Finset.mem_univ _, ?_⟩
      simp [periodicFootprintPiece, projectedPieceTiles]
    · have ha : footprintWallActive S v.val d := by
        have hsel := hqr.2
        rw [hd] at hsel
        change transverseProjection r.val.1 = footprintSquareLift v.val at hr
        fin_cases d <;> simpa [footprintWallActive, S, hr] using hsel
      apply Finset.mem_biUnion.mpr
      refine ⟨Sum.inr (v, d), Finset.mem_univ _, ?_⟩
      simp only [periodicFootprintPiece, ha, ite_true, projectedPieceTiles]
      exact Finset.mem_image.mpr ⟨_, hrow, rfl⟩
  · intro ht
    change t ∈ Finset.univ.biUnion
      (fun i => projectedPieceTiles n Θ₁ Θ₂ (periodicFootprintPiece φ S i)) at ht
    obtain ⟨i, _, ht⟩ := Finset.mem_biUnion.mp ht
    cases i with
    | inl v =>
      simp only [periodicFootprintPiece, projectedPieceTiles, Finset.mem_singleton] at ht
      subst t
      refine ⟨φ.dot (footprintSquareLift v.val), ?_, rfl⟩
      change QuotientAddGroup.mk (footprintSquareLift v.val) ∈ S ∧ True
      exact ⟨by simpa using v.property, trivial⟩
    | inr vd =>
      rcases vd with ⟨v, d⟩
      by_cases ha : footprintWallActive S v.val d
      · simp only [periodicFootprintPiece, ha, ite_true, projectedPieceTiles] at ht
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
        let q : SurfacePlaquette φ.spin :=
          ⟨(_, _), φ.wallFace (footprintSquareLift v.val) d k (Finset.mem_range.mp hk)⟩
        refine ⟨q, ?_, ?_⟩
        · constructor
          · change QuotientAddGroup.mk (footprintSquareLift v.val) ∈ S
            simpa using v.property
          · change (match (if d = 0 then 1 else 2 : Fin 3) with
              | 0 => True | 1 => _ | 2 => _)
            fin_cases d <;> exact ha
        · exact congrArg (projectPeriodicTile n Θ₁ Θ₂) (φ.wallRow_tile _ _ _).symm
      · simp [periodicFootprintPiece, ha, projectedPieceTiles, StraightRow.tiles] at ht

/-- The transverse class of a surface face is determined by its quotient tile. -/
theorem PeriodicFootprintReference.projectFace_transverse_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q r : SurfacePlaquette φ.spin)
    (he : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin r)) :
    (QuotientAddGroup.mk (transverseProjection q.val.1) : TransverseTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (transverseProjection r.val.1) := by
  obtain ⟨γ, ⟨p, hp⟩, hc, _⟩ := (φ.projectFace_eq_iff q r).mp he
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨p, ?_⟩
  rw [hc, map_add, ← hp]
  change transversePeriods n Θ₁ Θ₂ p = _
  abel

/-- The square and normal indexing a cover piece. -/
def footprintPieceOwner {n Θ₁ Θ₂ : ℕ+} {S : Finset (TransverseTorus n Θ₁ Θ₂)} :
    (↥S ⊕ (↥S × Fin 2)) → TransverseTorus n Θ₁ Θ₂ × Fin 3
  | .inl v => (v.val, 0)
  | .inr (v, d) => (v.val, if d = 0 then 1 else 2)

/-- Different local cover indices have different square/normal pairs. -/
theorem footprintPieceOwner_injective {n Θ₁ Θ₂ : ℕ+}
    {S : Finset (TransverseTorus n Θ₁ Θ₂)} :
    Function.Injective (@footprintPieceOwner n Θ₁ Θ₂ S) := by
  intro i j hij
  cases i with
  | inl v =>
    cases j with
    | inl w =>
      congr 1
      exact Subtype.ext (congrArg Prod.fst hij)
    | inr wd => rcases wd with ⟨w, d⟩; fin_cases d <;> simp [footprintPieceOwner] at hij
  | inr vd =>
    rcases vd with ⟨v, d⟩
    cases j with
    | inl w => fin_cases d <;> simp [footprintPieceOwner] at hij
    | inr we =>
      rcases we with ⟨w, e⟩
      have hv : v = w := Subtype.ext (congrArg Prod.fst hij)
      subst w
      fin_cases d <;> fin_cases e <;> simp_all [footprintPieceOwner]

/-- A tile in a local piece has a physical face with the indexed square and normal. -/
theorem periodicFootprintPiece_member_face {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset (TransverseTorus n Θ₁ Θ₂))
    (i : ↥S ⊕ (↥S × Fin 2)) (t : PeriodicTile n Θ₁ Θ₂)
    (ht : t ∈ projectedPieceTiles n Θ₁ Θ₂ (periodicFootprintPiece φ S i)) :
    ∃ q : SurfacePlaquette φ.spin,
      t = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∧
      (QuotientAddGroup.mk (transverseProjection q.val.1), q.val.2) = footprintPieceOwner i := by
  cases i with
  | inl v =>
    simp only [periodicFootprintPiece, projectedPieceTiles, Finset.mem_singleton] at ht
    refine ⟨φ.dot (footprintSquareLift v.val), ht, ?_⟩
    exact Prod.ext (footprintSquareLift_mk v.val) rfl
  | inr vd =>
    rcases vd with ⟨v, d⟩
    by_cases ha : footprintWallActive S v.val d
    · simp only [periodicFootprintPiece, ha, ite_true, projectedPieceTiles] at ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      refine ⟨⟨(_, _), φ.wallFace (footprintSquareLift v.val) d k (Finset.mem_range.mp hk)⟩,
        congrArg (projectPeriodicTile n Θ₁ Θ₂) (φ.wallRow_tile _ _ _), ?_⟩
      exact Prod.ext (footprintSquareLift_mk v.val) rfl
    · simp [periodicFootprintPiece, ha, projectedPieceTiles, StraightRow.tiles] at ht

/-- The quotient footprint cover has multiplicity one. -/
theorem periodicFootprintPiece_disjoint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset (TransverseTorus n Θ₁ Θ₂))
    (i j : ↥S ⊕ (↥S × Fin 2)) (t : PeriodicTile n Θ₁ Θ₂)
    (hi : t ∈ projectedPieceTiles n Θ₁ Θ₂ (periodicFootprintPiece φ S i))
    (hj : t ∈ projectedPieceTiles n Θ₁ Θ₂ (periodicFootprintPiece φ S j)) : i = j := by
  obtain ⟨q, htq, hq⟩ := periodicFootprintPiece_member_face φ S i t hi
  obtain ⟨r, htr, hr⟩ := periodicFootprintPiece_member_face φ S j t hj
  have he := htq.symm.trans htr
  apply footprintPieceOwner_injective
  rw [← hq, ← hr]
  exact Prod.ext (φ.projectFace_transverse_eq q r he) ((φ.projectFace_eq_iff q r).mp he).choose_spec.2.2

/-- A tile belongs to at most one piece of the quotient footprint cover. -/
theorem periodicFootprintPiece_multiplicity {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset (TransverseTorus n Θ₁ Θ₂))
    (t : PeriodicTile n Θ₁ Θ₂) :
    (Finset.univ.filter (fun i => t ∈ projectedPieceTiles n Θ₁ Θ₂
      (periodicFootprintPiece φ S i))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact periodicFootprintPiece_disjoint φ S i j t
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- `prop:periodic-witness#footprint-stack-cover`, the proof of Proposition 3.10 [`prop:periodic-witness`].
There are at most twenty-five dots and fifty complete wall rows per support
square. Their union is the actual quotient footprint and has multiplicity one.
Every row lies in the reference tiling and projects injectively. The local
count and cover hold for every support, hence in particular for connected
supports with embedded neighborhoods as in the source. -/
theorem periodicWitness_footprintStackCover (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    let S := periodicFootprintNeighborhood n Θ₁ Θ₂ D
    let I := ↥S ⊕ (↥S × Fin 2)
    let pieces := periodicFootprintPiece φ S
    Fintype.card ↥S ≤ 25 * D.card ∧
      Fintype.card (↥S × Fin 2) ≤ 50 * D.card ∧
      Fintype.card I ≤ 75 * D.card ∧
      periodicFootprintTiles φ D =
        (Finset.univ.biUnion fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i) :
          Finset (PeriodicTile n Θ₁ Θ₂)) ∧
      (∀ i J, pieces i = .inr J →
        (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) ∧
      (∀ t : PeriodicTile n Θ₁ Θ₂,
        (Finset.univ.filter (fun i => t ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i))).card ≤ 1) := by
  dsimp only
  have hc := periodicFootprintNeighborhood_card_le n Θ₁ Θ₂ D
  refine ⟨?_, ?_, ?_, periodicFootprintPiece_cover φ D,
    periodicFootprintPiece_rows φ _, periodicFootprintPiece_multiplicity φ _⟩
  · simpa using hc
  · simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:periodic-witness#footprint-stack-cover`

```lean
theorem periodicWitness_footprintStackCover (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    let S := periodicFootprintNeighborhood n Θ₁ Θ₂ D
    let I := ↥S ⊕ (↥S × Fin 2)
    let pieces := periodicFootprintPiece φ S
    Fintype.card ↥S ≤ 25 * D.card ∧
      Fintype.card (↥S × Fin 2) ≤ 50 * D.card ∧
      Fintype.card I ≤ 75 * D.card ∧
      periodicFootprintTiles φ D =
        (Finset.univ.biUnion fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i) :
          Finset (PeriodicTile n Θ₁ Θ₂)) ∧
      (∀ i J, pieces i = .inr J →
        (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) ∧
      (∀ t : PeriodicTile n Θ₁ Θ₂,
        (Finset.univ.filter (fun i => t ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i))).card ≤ 1)
```

* Torus / positive windings: `n Θ₁ Θ₂ : ℕ+`.
* Reference monotone surface: `φ : PeriodicFootprintReference n Θ₁ Θ₂`;
  its fields state monotonicity, fiber ends and physical Γ-periodicity.
* Every support: `D : Finset (TransverseTorus n Θ₁ Θ₂)`; the cover count
  holds for all D, including the source's connected supports.
* Embedded local neighborhoods: the counting and cover are valid without
  this restriction because quotient identifications only reduce their size.
* Quotient footprint: `periodicFootprintTiles φ D`, defined from actual
  reference faces over the lifted quotient neighborhood and internal edges.
* At most 25|D| dots: `Fintype.card ↥S ≤ 25 * D.card`; `inl` pieces are dots.
* At most 50|D| complete stacks: `Fintype.card (↥S × Fin 2) ≤ 50 * D.card`;
  `inr` pieces are complete wall rows on internal edges; inactive edges have
  length zero, the actual empty wall contribution.
* Cover applies with C₀=75 and m=|D|: `Fintype.card I ≤ 75 * D.card`, the
  exact union equality, and the final multiplicity bound (in fact one).
* Every stack lifts to a finite straight row in the reference tiling:
  `J : StraightRow` and `(J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin`.
* No two stack faces identify: `Set.InjOn (projectPeriodicTile ...) (J.tiles : Set _)`.

-/
