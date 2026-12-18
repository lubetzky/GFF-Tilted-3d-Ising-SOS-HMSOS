-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintPaths
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProximity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrapping

/-!
# The covered quotient footprint and its noncontractible paths

The proof of Proposition 3.10 [`prop:periodic-witness`] uses the image of the actual lifted footprint. This
file identifies it with the finite quotient-pattern carrier and transfers
the nonzero physical deck displacement to the diagonal Euclidean cover.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Metric TiltedIsing.Impl.Tetris
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The finite pattern of the actual quotient footprint, the proof of Proposition 3.10 [`prop:periodic-witness`].
The equality with the independently defined selected reference faces is
`periodicFootprintPattern_coe`. -/
def periodicFootprintPattern {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  Finset.univ.biUnion fun i => projectedPieceTiles n Θ₁ Θ₂
    (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D) i)

@[simp] theorem periodicFootprintPattern_coe {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (periodicFootprintPattern φ D : Set _) = periodicFootprintTiles φ D :=
  (periodicFootprintPiece_cover φ D).symm

/-- The two projected endpoints of an actual surface face are exactly the
endpoints used in the quotient pattern support. -/
theorem surfaceFace_project_endpoints (n Θ₁ Θ₂ : ℕ+)
    (σ : (ℤ × ℤ × ℤ) → Bool) (q : SurfacePlaquette σ) :
    (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge σ q)).1 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge σ q).1 ∧
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge σ q)).1
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge σ q)).2 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge σ q).2 := by
  have hb : (surfacePlaquetteEdge σ q).1.2 = true := by
    rcases q with ⟨⟨c, i⟩, hq⟩; fin_cases i <;> rfl
  simp only [projectPeriodicTile, hb, ite_true]
  have ha : honeycomb.Adj (surfacePlaquetteEdge σ q).1 (surfacePlaquetteEdge σ q).2 :=
    plaquetteEdge_adj _ _
  exact ⟨trivial, by rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation ha]⟩

/-- The quotient footprint's whole closed region is exactly the projection
of its actual lifted faces, the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem periodicFootprintRegion_eq_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicCoveredSupportRegion n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) =
      flatTorusProjection n Θ₁ Θ₂ '' liftedFootprintRegion φ D := by
  classical
  ext x
  constructor
  · intro hx
    rw [periodicCoveredSupportRegion_eq_biUnion] at hx
    obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    have ht' : t ∈ periodicFootprintTiles φ D := by
      simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using ht
    obtain ⟨q, hq, rfl⟩ := ht'
    have hep := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu
    · rw [hu, hep.1, quotientTriangleRegion_projection] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, footprintFace_region_subset φ D q hq (Or.inl hy), rfl⟩
    · rw [hu, hep.2, quotientTriangleRegion_projection] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, footprintFace_region_subset φ D q hq (Or.inr hy), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨e, ⟨q, hq, rfl⟩, hy⟩ := Set.mem_iUnion₂.mp hy
    have ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈
        periodicFootprintPattern φ D := by
      rw [← Finset.mem_coe, periodicFootprintPattern_coe]
      exact ⟨q, hq, rfl⟩
    have hep := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
    rw [periodicCoveredSupportRegion_eq_biUnion]
    rcases hy with hy | hy
    · refine Set.mem_iUnion₂.mpr ⟨quotientHex _ (surfacePlaquetteEdge φ.spin q).1, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨_, ht, by simp [hep.1]⟩
      · rw [quotientTriangleRegion_projection]; exact ⟨y, hy, rfl⟩
    · refine Set.mem_iUnion₂.mpr ⟨quotientHex _ (surfacePlaquetteEdge φ.spin q).2, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨_, ht, by simp [hep.2]⟩
      · rw [quotientTriangleRegion_projection]; exact ⟨y, hy, rfl⟩

/-- The footprint of a wrapping support has a path with nonzero diagonal
period displacement, as asserted in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem periodicFootprint_nonzero_lift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hwrap : PeriodicSupportWraps D) :
    ∃ x γ : GeometryPlane, γ ∈ orthonormalPeriodLattice n Θ₁ Θ₂ ∧ γ ≠ 0 ∧
      JoinedIn (diagonalEuclidean '' liftedFootprintRegion φ D) x (x + γ) := by
  obtain ⟨a, b, p, hp, hb, ⟨w⟩⟩ := hwrap
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hdγ : diagProj γ ∈ diagonalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hγne : γ ≠ 0 := by
    intro hz
    apply hp
    exact physicalPeriods_injective n Θ₁ Θ₂ (hz.trans (map_zero _).symm)
  have hdne : diagProj γ ≠ 0 := by
    intro hz
    apply hγne
    exact diagonalProjection_injOn n Θ₁ Θ₂ hγ (physicalLattice n Θ₁ Θ₂).zero_mem
      (by change diagProj γ = diagProj 0; simpa [diagProj] using hz)
  let dγ := diagonalEuclideanEquiv (realHex (diagProj γ))
  have hdmem : dγ ∈ orthonormalPeriodLattice n Θ₁ Θ₂ :=
    ⟨realHex (diagProj γ), ⟨diagProj γ, hdγ, rfl⟩, rfl⟩
  have hdγne : dγ ≠ 0 := by
    intro hz
    have hreal : realHex (diagProj γ) = 0 :=
      diagonalEuclideanEquiv.injective (hz.trans (map_zero _).symm)
    apply hdne
    apply Prod.ext
    · have hh := congrArg Prod.fst hreal
      change ((diagProj γ).1 : ℝ) = 0 at hh
      exact_mod_cast hh
    · have hh := congrArg Prod.snd hreal
      change ((diagProj γ).2 : ℝ) = 0 at hh
      exact_mod_cast hh
  have hpath := footprintDots_joinedIn_walk φ D w
  have hdot : φ.dotAnchor b.val = φ.dotAnchor a.val + realHex (diagProj γ) := by
    rw [hb]
    exact φ.dotAnchor_period a.val γ hγ
  have hpath' := hpath.map diagonalEuclideanEquiv.continuous.continuousOn
  have he : (diagonalEuclideanEquiv : DiagonalPoint → GeometryPlane) = diagonalEuclidean :=
    funext diagonalEuclideanEquiv_apply
  refine ⟨diagonalEuclidean (φ.dotAnchor a.val), dγ, hdmem, hdγne, ?_⟩
  simpa only [hdot, map_add, diagonalEuclideanEquiv_apply, dγ, he] using hpath'

/-- In particular the actual quotient footprint has diameter at least λ/2,
which strengthens the λ/4 estimate in the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem periodicFootprint_wrapping_diameter {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (hwrap : PeriodicSupportWraps D) :
    flatTorusSystole n Θ₁ Θ₂ / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) := by
  obtain ⟨x, γ, hγ, hne, hpath⟩ := periodicFootprint_nonzero_lift φ D hwrap
  have hd := torusDiameter_lower_of_nonzero_lift n Θ₁ Θ₂ _ hγ hne hpath
  unfold periodicCoveredDiameter
  rw [periodicFootprintRegion_eq_image, Set.image_image]
  convert hd using 1
  congr 1
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨diagonalEuclidean y, ⟨y, hy, rfl⟩, orthonormalTorusEquiv_projection n Θ₁ Θ₂ y⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, orthonormalTorusEquiv_projection n Θ₁ Θ₂ y⟩

end
end TiltedIsing.Impl.Lozenge
