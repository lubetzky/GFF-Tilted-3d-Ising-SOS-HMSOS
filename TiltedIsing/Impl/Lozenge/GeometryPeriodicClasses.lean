-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-!
# The six classes of the periodic stack witness

The classes of the proof of Proposition 3.6 [`prop:stack-witness`] are the projections of the corresponding
planar class unions, as prescribed in the proof of Proposition 3.10 [`prop:periodic-witness`]. Their centers are
actual projected row-tile centers, and their supports are the actual
quotient tiling closures used by periodic enumeration.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric

noncomputable section

local instance geometryPeriodicClassesQuotientDecidableEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

/-- All distinct projected tiles in one of the six source classes,
retaining all period crossings (the proof of Proposition 3.6 [`prop:stack-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def projectedTubeClassTiles {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow)
    (p : Fin 3 × Fin 3) (R : ℝ) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  (Set.toFinite (projectPeriodicTile n Θ₁ Θ₂ '' tubeClass φ rows Finset.univ p R)).toFinset

/-- The finite set of projected centers for a class core. -/
def projectedTubeClassCenters {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (rows : ι → StraightRow) (p : Fin 3 × Fin 3) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact (tubeClassCenters rows p).image (orthonormalTorusProjection n Θ₁ Θ₂)

/-- Projecting the whole planar core gives exactly the flat ball union
at the projected centers, without an embedded-ball restriction. -/
theorem projectedTubeClassCore {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (rows : ι → StraightRow) (p : Fin 3 × Fin 3) (R : ℝ) :
    flatTorusProjection n Θ₁ Θ₂ '' tubeClassCore rows Finset.univ p R =
      flatTorusBallUnion n Θ₁ Θ₂ (projectedTubeClassCenters n Θ₁ Θ₂ rows p : Set _) R := by
  classical
  rw [projectedTubeClassCenters, Finset.coe_image,
    flatTorusBallUnion_eq_orthonormalRegion, orthonormalTorusRegion_eq_image,
    tubeClassCore_eq_preimage_ballUnion]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨diagonalEuclidean x, hx,
      orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂ x⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨diagonalEuclideanEquiv.symm x, ?_, ?_⟩
    · change diagonalEuclideanEquiv (diagonalEuclideanEquiv.symm x) ∈
        ballUnion (tubeClassCenters rows p : Set GeometryPlane) R
      simpa only [diagonalEuclideanEquiv.apply_symm_apply] using hx
    · have h := orthonormalTorusProjection_diagonalEuclidean n Θ₁ Θ₂
        (diagonalEuclideanEquiv.symm x)
      simpa only [diagonalEuclideanEquiv_apply,
        diagonalEuclideanEquiv.apply_symm_apply] using h.symm

/-- The quotient support of a projected class is the tiling closure of
its flat radius-R ball union (the proof of Proposition 3.6 [`prop:stack-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem projectedTubeClass_support {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (rows : ι → StraightRow) (p : Fin 3 × Fin 3) (R : ℝ) :
    TorusPatterns.lozengePatternSupport
      (periodicTilePattern n Θ₁ Θ₂ (projectedTubeClassTiles n Θ₁ Θ₂ φ rows p R)) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ
        (flatTorusBallUnion n Θ₁ Θ₂ (projectedTubeClassCenters n Θ₁ Θ₂ rows p : Set _) R) := by
  classical
  rw [← projectedTubeClassCore]
  have hA : IsOpen (tubeClassCore rows Finset.univ p R) := by
    rw [tubeClassCore_eq_preimage_ballUnion]
    exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).preimage
      diagonalEuclideanEquiv.continuous
  ext v
  rw [mem_quotientTilingClosureSupport_image n Θ₁ Θ₂ φ hφ M hM hA]
  constructor
  · intro hv
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨e, he, rfl⟩ := (Set.Finite.mem_toFinset _).mp hq
    have heφ : e ∈ φ := by
      rw [tubeClass_eq_tilingClosure] at he
      exact he.1
    rw [periodicTileEdge_project n Θ₁ Θ₂ e (hφ.1 e heφ)] at hvf
    have hv' : v = quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ∨
        v = quotientHex (diagonalLattice n Θ₁ Θ₂) e.2 := by
      simpa only [Sym2.map_mk, Sym2.mem_toFinset, Sym2.mem_iff] using hvf
    rcases hv' with rfl | rfl
    · exact ⟨e.1, e, (tubeClass_eq_tilingClosure φ rows Finset.univ p R) ▸ he,
        Or.inl rfl, rfl⟩
    · exact ⟨e.2, e, (tubeClass_eq_tilingClosure φ rows Finset.univ p R) ▸ he,
        Or.inr rfl, rfl⟩
  · rintro ⟨u, e, he, hu, rfl⟩
    have hec : e ∈ tubeClass φ rows Finset.univ p R := by
      rwa [tubeClass_eq_tilingClosure]
    apply Finset.mem_biUnion.mpr
    refine ⟨periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ e), ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨projectPeriodicTile n Θ₁ Θ₂ e,
        (Set.Finite.mem_toFinset _).mpr ⟨e, hec, rfl⟩, rfl⟩
    · rw [periodicTileEdge_project n Θ₁ Θ₂ e (hφ.1 e he.1)]
      rcases hu with rfl | rfl <;> simp

/-- The six projected classes and the original quotient remainder
recover exactly the deterministic witness (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicStackEnlargement_class_decomposition {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (L R : ℝ) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R =
      (⋃ i : Fin 6, (projectedTubeClassTiles n Θ₁ Θ₂ φ
        (retainedRow pieces L) (sixTubeClassPair i) R : Set _)) ∪
      (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _) := by
  simp only [projectedTubeClassTiles, Set.Finite.coe_toFinset,
    periodicStackEnlargement, projectedTube]
  have hi := congrArg (fun S => projectPeriodicTile n Θ₁ Θ₂ '' S)
    (iUnion_sixTubeClass φ (retainedRow pieces L) R)
  simp only [Set.image_iUnion] at hi
  rw [hi]

end

end TiltedIsing.Impl.Lozenge
