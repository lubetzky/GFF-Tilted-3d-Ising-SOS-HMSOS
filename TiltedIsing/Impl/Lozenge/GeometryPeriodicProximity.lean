-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicRegions
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity

/-!
# Proximity and diameter of the same periodic enlargement

See the proof of Proposition 3.6 [`prop:stack-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]: projection is nonexpansive, so every
point of a projected tube remains within R+12 of its original projected
row. The argument uses the whole covered region, not just tile anchors.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric

noncomputable section

local instance geometryPeriodicProximityQuotientDecidableEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

local instance geometryPeriodicProximityTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Region inclusion follows from support inclusion. -/
theorem periodicCoveredSupportRegion_mono (n Θ₁ Θ₂ : ℕ+)
    {V E : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))} (h : V ⊆ E) :
    periodicCoveredSupportRegion n Θ₁ Θ₂ V ⊆ periodicCoveredSupportRegion n Θ₁ Θ₂ E := by
  intro x hx
  obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨u, h hu, hx⟩

/-- Projection of a planar pattern's whole region is the region of
its projected support. All representatives of each triangle agree. -/
theorem periodicCoveredSupportRegion_image (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (HexVertex × HexVertex)) :
    periodicCoveredSupportRegion n Θ₁ Θ₂
      ((triangleSupport U).image (quotientHex (diagonalLattice n Θ₁ Θ₂))) =
      flatTorusProjection n Θ₁ Θ₂ '' coveredRegion (U : Set _) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
    have hxv : x ∈ flatTorusProjection n Θ₁ Θ₂ '' triangleRegion v :=
      (triangleRegion_projection_eq n Θ₁ Θ₂ hvu).symm ▸ hxu
    obtain ⟨z, hz, rfl⟩ := hxv
    obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff U v).mp hv
    refine ⟨z, Set.mem_iUnion₂.mpr ⟨e, he, ?_⟩, rfl⟩
    rcases hve with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz
    rcases hze with hz | hz
    · exact Set.mem_iUnion₂.mpr ⟨e.1, Finset.mem_image.mpr
        ⟨e.1, (mem_triangleSupport_iff U _).mpr ⟨e, he, Or.inl rfl⟩, rfl⟩, z, hz, rfl⟩
    · exact Set.mem_iUnion₂.mpr ⟨e.2, Finset.mem_image.mpr
        ⟨e.2, (mem_triangleSupport_iff U _).mpr ⟨e, he, Or.inr rfl⟩, rfl⟩, z, hz, rfl⟩

/-- Projection sends a planar metric neighborhood into the corresponding
flat torus neighborhood. -/
theorem flatTorusProjection_thickening_subset (n Θ₁ Θ₂ : ℕ+)
    (S : Set DiagonalPoint) (t : ℝ) :
    flatTorusProjection n Θ₁ Θ₂ '' (diagonalEuclidean ⁻¹' thickening t (diagonalEuclidean '' S)) ⊆
      flatTorusThickening n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ '' S) t := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hxy⟩ := mem_thickening_iff.mp hx
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ t _).mpr
  refine ⟨flatTorusProjection n Θ₁ Θ₂ y, ⟨y, hy, rfl⟩, ?_⟩
  have hh := flatTorusDist_projection_le n Θ₁ Θ₂ (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv y)
  rw [orthonormalTorusProjection_diagonalEuclidean, orthonormalTorusProjection_diagonalEuclidean] at hh
  exact hh.trans_lt hxy

/-- The whole projected tube is within R+12 of the projected row. -/
theorem projectedTube_subset_thickening (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (J : StraightRow) {R : ℝ} (hR : 2 ≤ R) :
    periodicCoveredSupportRegion n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset) ⊆
      flatTorusThickening n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ (J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)))) (R + 12) := by
  classical
  let U := (straightTube_finite φ hφ J hR).toFinset
  have hU : (U : Set _) = straightTube φ J R := Set.Finite.coe_toFinset _
  have hproj : (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset =
      U.image (projectPeriodicTile n Θ₁ Θ₂) := by ext q; simp [U, projectedTube]
  rw [hproj, periodicPatternSupport_project n Θ₁ Θ₂ U (by
    intro e he
    exact hφ.1 e ((Set.Finite.mem_toFinset _).mp he).1),
    periodicCoveredSupportRegion_image, periodicPatternSupport_project n Θ₁ Θ₂ J.tiles (by
      intro e he
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
      exact (honeycomb_adj_black_iff _ _).mpr ⟨_, rfl⟩), periodicCoveredSupportRegion_image]
  rw [hU]
  apply le_trans _ (flatTorusProjection_thickening_subset n Θ₁ Θ₂ _ _)
  apply Set.image_mono
  intro x hx
  exact straightTube_subset_thickening φ hφ J R ⟨x, hx, rfl⟩

/-- The periodic enlargement lies within 7R of the original covered
pattern, derived from the original cover (the proof of Proposition 3.6 [`prop:stack-witness`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicStackEnlargement_subset_thickening_of_eq {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R) :
    periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ⊆
      flatTorusThickening n Θ₁ Θ₂
        (periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T)) (7 * R) := by
  classical
  intro x hx
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q, hq, huq⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ W _).mp hu
  have hqW : q ∈ periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R := by rw [← hW]; exact hq
  apply (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ _ x).mpr
  rcases hqW with hqTube | hqRem
  · obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hqTube
    let J := retainedRow pieces L j
    let U := (projectedTube_finite n Θ₁ Θ₂ φ hφ J hR).toFinset
    have hqU : q ∈ U := (Set.Finite.mem_toFinset _).mpr hqj
    have hxU : x ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ U) :=
      Set.mem_iUnion₂.mpr ⟨u, (mem_periodicPatternSupport_iff n Θ₁ Θ₂ U _).mpr ⟨q, hqU, huq⟩, hxu⟩
    have hxnear := projectedTube_subset_thickening n Θ₁ Θ₂ φ hφ J hR hxU
    obtain ⟨y, hy, hxy⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ _ _ x).mp hxnear
    have hrow : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) ⊆ T := by
      intro r hr
      rw [hcover]
      apply Finset.mem_biUnion.mpr
      refine ⟨j.val, Finset.mem_univ _, ?_⟩
      rwa [retainedRow_piece pieces L j]
    exact ⟨y, periodicCoveredSupportRegion_mono n Θ₁ Θ₂
      (periodicPatternSupport_mono n Θ₁ Θ₂ hrow) hy, hxy.trans_le (by linarith)⟩
  · have hqT := periodicRowRemainder_subset n Θ₁ Θ₂ T pieces L hqRem
    have hxT : x ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) :=
      Set.mem_iUnion₂.mpr ⟨u, (mem_periodicPatternSupport_iff n Θ₁ Θ₂ T _).mpr ⟨q, hqT, huq⟩, hxu⟩
    refine ⟨x, hxT, ?_⟩
    simpa [flatTorusDist] using (show (0 : ℝ) < 7 * R by linarith)

/-- Finite quotient covered regions are compact in the topology. -/
theorem isCompact_periodicCoveredSupportRegion (n Θ₁ Θ₂ : ℕ+)
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    IsCompact (periodicCoveredSupportRegion n Θ₁ Θ₂ V) := by
  rw [periodicCoveredSupportRegion_eq_biUnion]
  exact V.isCompact_biUnion fun v hv => (isCompact_triangleRegion _).image continuous_quotient_mk'

/-- The source's two diameter comparisons for the same deterministic
periodic enlargement, with torus-metric diameter (Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicStackEnlargement_diameter_of_eq {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (hrows : ∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R) :
    periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) ≤
      periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ∧
    periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) ≤
      periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T) + 14 * R := by
  let A := periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ T)
  let B := periodicCoveredSupportRegion n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W)
  let e := orthonormalTorusEquiv n Θ₁ Θ₂
  have hbA : Bornology.IsBounded (e '' A) :=
    ((isCompact_periodicCoveredSupportRegion n Θ₁ Θ₂ _).image
      (continuous_orthonormalTorusEquiv n Θ₁ Θ₂)).isBounded
  have hbB : Bornology.IsBounded (e '' B) :=
    ((isCompact_periodicCoveredSupportRegion n Θ₁ Θ₂ _).image
      (continuous_orthonormalTorusEquiv n Θ₁ Θ₂)).isBounded
  have hTW : T ⊆ W := by
    intro q hq
    rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L hR hrows hq
  have hAB : A ⊆ B := periodicCoveredSupportRegion_mono n Θ₁ Θ₂
    (periodicPatternSupport_mono n Θ₁ Θ₂ hTW)
  have hnear : e '' B ⊆ thickening (7 * R) (e '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := periodicStackEnlargement_subset_thickening_of_eq n Θ₁ Θ₂ φ hφ T W pieces L hR hcover hW hx
    obtain ⟨y, hy, hxy⟩ := (mem_flatTorusThickening_iff n Θ₁ Θ₂ A _ x).mp h
    exact mem_thickening_iff.mpr ⟨e y, ⟨y, hy, rfl⟩, hxy⟩
  change diam (e '' A) ≤ diam (e '' B) ∧ diam (e '' B) ≤ diam (e '' A) + 14 * R
  exact ⟨diam_mono (Set.image_mono hAB) hbB,
    (diam_mono hnear hbA.thickening).trans (by
      have hh := diam_thickening_le (e '' A) (show 0 ≤ 7 * R by linarith)
      linarith)⟩

end

end TiltedIsing.Impl.Lozenge
