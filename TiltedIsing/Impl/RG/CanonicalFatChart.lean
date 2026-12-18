-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalFatRotation

/-! # The actual small canonical region embeds in the flat torus

§4.1.1 [`sec:canonical-extension`]. Paths inside the planar lift confine all centroids to
one sheet; the full closed triangles lie within four further units.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge Set MeasureTheory
noncomputable section
local instance canonicalFatChartVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance canonicalFatChartTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The whole closed covered region rotates with its edge pattern. -/
theorem canonicalCoveredRegion_rotation (T : Finset (HexVertex × HexVertex)) :
    coveredRegion (T.image sortingRotateEdge : Set _) =
      sortingPlaneRotation '' coveredRegion (T : Set _) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    rw [lozengeRegion_sortingRotateEdge] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,mem_iUnion₂.mpr ⟨f,hf,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hy
    apply mem_iUnion₂.mpr
    refine ⟨sortingRotateEdge e,Finset.mem_image.mpr ⟨e,he,rfl⟩,?_⟩
    rw [lozengeRegion_sortingRotateEdge]
    exact ⟨y,hy,rfl⟩

/-- Projection of an extendable canonical lift is the whole torus region. -/
theorem CanonicalPlanarExtension.region_projects {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P) :
    flatTorusProjection n Θ₁ Θ₂ '' (sortingPlaneRotation '' coveredRegion (E.pattern : Set _)) =
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) := by
  classical
  let U := E.pattern.image sortingRotateEdge
  have hu : ∀ e ∈ U, honeycomb.Adj e.1 e.2 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact sortingRotateHex_adj (E.reference.isPerfectMatching.1 _ (E.in_reference hf))
  have hp : U.image (projectPeriodicTile n Θ₁ Θ₂) = P := by
    rw [Finset.image_image]
    exact E.projects
  rw [← canonicalCoveredRegion_rotation]
  rw [← periodicCoveredSupportRegion_image]
  have hedges : ∀ e ∈ periodicTilePattern n Θ₁ Θ₂ P,
      e ∈ (honeycombTorus n Θ₁ Θ₂).edgeSet := by
    intro e he
    rw [← hp,periodicTilePattern_project n Θ₁ Θ₂ U hu] at he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact (quotientHoneycomb_adj_iff _ _ _).mpr ⟨f.1,f.2,rfl,rfl,hu f hf⟩
  rw [torusCoveredRegion_eq_supportRegion _ _ _ _ hedges,periodicTilePattern_support]
  congr 1
  exact (periodicPatternSupport_project n Θ₁ Θ₂ U hu).symm.trans
    (congrArg (periodicPatternSupport n Θ₁ Θ₂) hp)

/-- The rotated finite covered region is measurable, including boundaries. -/
theorem canonicalCoveredRegion_measurable (T : Finset (HexVertex × HexVertex)) :
    MeasurableSet (sortingPlaneRotation '' coveredRegion (T : Set _)) := by
  rw [← canonicalCoveredRegion_rotation]
  apply IsCompact.measurableSet
  apply Finset.isCompact_biUnion
  intro e he
  exact (isCompact_triangleRegion e.1).union (isCompact_triangleRegion e.2)

/-- Small connected canonical lifts project injectively on their entire
closed region, not just on their tile codes, §4.1.1 [`sec:canonical-extension`]. -/
theorem CanonicalPlanarExtension.region_injective
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (hs : IsSmallCanonicalPattern K hK P) :
    Set.InjOn (flatTorusProjection n Θ₁ Θ₂)
      (sortingPlaneRotation '' coveredRegion (E.pattern : Set _)) := by
  let D := periodicLocalityCutoff K hK * (n : ℕ)
  have hD : 0 ≤ D := mul_nonneg (periodicLocalityCutoff_pos K hK).le (Nat.cast_nonneg _)
  have hper : 6*(D+5) < (n : ℕ) := by
    have hh := mul_le_mul_of_nonneg_right (periodicLocalityCutoff_le K hK)
      (Nat.cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℕ))
    have hn' : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
    dsimp [D] at *
    linarith
  obtain ⟨root⟩ := E.connected.nonempty
  let a := fun v => triangleCenter (sortingRotateHex v)
  let W := torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  have hmem : ∀ v ∈ triangleSupport E.pattern,
      flatTorusProjection n Θ₁ Θ₂ (a v) ∈ W := by
    intro v hv
    obtain ⟨e,he,hve⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hp : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈ P := by
      rw [← E.projects]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    exact selectedTile_centroid_mem_region P _
      (sortingRotateHex_adj (E.reference.isPerfectMatching.1 _ (E.in_reference he))) hp _
      (hve.elim (fun h => Or.inl (congrArg sortingRotateHex h))
        (fun h => Or.inr (congrArg sortingRotateHex h)))
  have hc := connectedLift_confined honeycomb _ a W (a root.val) D
    (by linarith) E.connected hmem hs (hmem root.val root.property)
    (fun u _ v _ h => honeycomb_triangleCenter_step (sortingRotateHex_adj h))
    root.val root.property (by simp only [periodDistance_eq_orthonormal_dist,dist_self]; linarith)
  have hbound : ∀ x ∈ sortingPlaneRotation '' coveredRegion (E.pattern : Set _),
      periodDistance true x (a root.val) ≤ D+5 := by
    rintro x ⟨y,hy,rfl⟩
    obtain ⟨e,he,hye⟩ := mem_iUnion₂.mp hy
    obtain ⟨v,hv,hyv⟩ : ∃ v ∈ triangleSupport E.pattern, y ∈ triangleRegion v := by
      rcases hye with hy | hy
      · exact ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩,hy⟩
      · exact ⟨e.2,(mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inr rfl⟩,hy⟩
    have h₁ := triangleRegion_anchor_dist_le_two v hyv
    have h₂ := triangleRegion_anchor_dist_le_two v (triangleCenter_mem_region v)
    change dist (diagonalEuclideanEquiv y) (diagonalEuclideanEquiv (latticePoint v.1)) ≤ 2 at h₁
    change dist (diagonalEuclideanEquiv (triangleCenter v)) (diagonalEuclideanEquiv (latticePoint v.1)) ≤ 2 at h₂
    have ht := dist_triangle (diagonalEuclidean y) (diagonalEuclidean (latticePoint v.1))
      (diagonalEuclidean (triangleCenter v))
    rw [dist_comm (diagonalEuclidean (latticePoint v.1))] at ht
    change dist (diagonalEuclideanEquiv y) (diagonalEuclideanEquiv (triangleCenter v)) ≤
      dist (diagonalEuclideanEquiv y) (diagonalEuclideanEquiv (latticePoint v.1)) +
      dist (diagonalEuclideanEquiv (triangleCenter v)) (diagonalEuclideanEquiv (latticePoint v.1)) at ht
    have hn : periodDistance true (sortingPlaneRotation y) (a v) ≤ 4 := by
      dsimp [a]
      rw [triangleCenter_sortingRotateHex,periodDistance_sortingRotation,
        periodDistance_eq_orthonormal_dist]
      linarith
    have htt := periodDistance_diagonal_triangle (sortingPlaneRotation y) (a v) (a root.val)
    linarith [hc v hv]
  intro x hx y hy hxy
  exact flatTorus_injectiveOn_ball n Θ₁ Θ₂ (a root.val) (D+5) hper
    (hbound x hx) (hbound y hy) hxy

/-- A small extendable planar fat pattern is fat on the torus at the
same error and radius, §4.1.1 [`sec:canonical-extension`]. -/
theorem CanonicalPlanarExtension.isFatTorus
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (hs : IsSmallCanonicalPattern K hK P) {ε r : {x : ℝ // 0 < x}}
    (hfat : IsFat (coveredRegion (E.pattern : Set _)) ε r) :
    IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) ε r := by
  have hf := isFatTorus_projection_of_injective n Θ₁ Θ₂ _ ε r
    (canonicalCoveredRegion_measurable E.pattern) (E.region_injective K hK hn hs)
    (canonicalIsFat_sortingRotation hfat)
  rwa [E.region_projects] at hf

end
end TiltedIsing.Impl.RG
