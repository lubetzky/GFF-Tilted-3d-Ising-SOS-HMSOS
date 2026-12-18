-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalTransfer

/-! # Physical coordinate chart of any small canonical planar extension

§4.2 [`sec:sos-canonical`]. Connectedness confines every
actual triangle to the root's embedded lift. The stepped-surface bound
then controls all physical face coordinates uniformly over references.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryCanonicalSectorChartTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The canonical cutoff is also small relative to both positive slopes. -/
theorem sosSmallLocalityCutoff_le_slope (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    sosSmallLocalityCutoff K hK ≤ sosCanonicalSlopeLower K hK / 10000 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Every triangle in a connected physical extension is confined to the
same rooted centroid ball, without a reference-periodicity hypothesis. -/
theorem SosCanonicalPlanarExtension.centroid_bounds {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : SosCanonicalPlanarExtension P)
    (D : ℝ) (hD : 0 ≤ D) (hperiod : 6*(D+2) < (n : ℝ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (root : HexVertex) (hroot : root ∈ triangleSupport E.pattern.tiles) :
    ∀ v ∈ triangleSupport E.pattern.tiles,
      periodDistance true (triangleCenter v) (triangleCenter root) ≤ D+1 := by
  let W := torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  have hmem : ∀ v ∈ triangleSupport E.pattern.tiles,
      flatTorusProjection n Θ₁ Θ₂ (triangleCenter v) ∈ W := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hep : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
      rw [← E.projects]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    exact selectedTile_centroid_mem_region P e (E.reference.isPerfectMatching.1 e (E.in_reference he)) hep v hve
  exact connectedPattern_centers_confined E.pattern.tiles E.pattern.connected W (triangleCenter root) D hperiod
    hmem hd (hmem root hroot) root hroot (by rw [planarHistory_periodDistance_eq_dist]; simp; linarith)

/-- Face coordinate width follows from a common centroid bound on any
actual planar reference, rather than assuming the reference is periodic. -/
theorem planarHistory_face_coordinate_width_of_centroid_bounds (φ : PlanarFootprintReference)
    (center : DiagonalPoint) (r : ℝ) (q s : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.spin) (hs : s ∈ orientedReferenceFaces φ.spin)
    (hqb : periodDistance true (triangleCenter (SosFinitePlanarHistory.faceTile q).1) center ≤ r)
    (hsb : periodDistance true (triangleCenter (SosFinitePlanarHistory.faceTile s).1) center ≤ r)
    (j : Fin 3) :
    |(cubeCoord q.1.1 j : ℝ) - (cubeCoord s.1.1 j : ℝ)| ≤ 30*r+31 := by
  have hq' : periodDistance true (diagonalCoordinates (planarHistory_faceCenter q)) center ≤ r+1 := by
    have hh := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter q))
      (triangleCenter (SosFinitePlanarHistory.faceTile q).1) center
    linarith [planarHistory_faceCenter_centroid_distance q]
  have hs' : periodDistance true (diagonalCoordinates (planarHistory_faceCenter s)) center ≤ r+1 := by
    have hh := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter s))
      (triangleCenter (SosFinitePlanarHistory.faceTile s).1) center
    linarith [planarHistory_faceCenter_centroid_distance s]
  have hs'' : periodDistance true center (diagonalCoordinates (planarHistory_faceCenter s)) ≤ r+1 := by
    simpa only [planarHistory_periodDistance_eq_dist, dist_comm] using hs'
  have ht := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter q)) center
    (diagonalCoordinates (planarHistory_faceCenter s))
  have hc := planarHistory_faceCoordinate_distance φ q s hq hs j
  linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryCanonicalSectorChart

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `sosSmallLocalityCutoff_le_slope`

```lean
theorem sosSmallLocalityCutoff_le_slope (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 sosSmallLocalityCutoff K hK ≤ sosCanonicalSlopeLower K hK / 10000
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `SosCanonicalPlanarExtension.centroid_bounds`

```lean
theorem SosCanonicalPlanarExtension.centroid_bounds {n Θ₁ Θ₂ : ℕ+}
 {P: Finset (PeriodicTile n Θ₁ Θ₂)} (E: SosCanonicalPlanarExtension P)
 (D: ℝ) (hD: 0 ≤ D) (hperiod: 6*(D+2) < (n: ℝ))
 (hd: HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) D)
 (root: HexVertex) (hroot: root ∈ triangleSupport E.pattern.tiles):
 ∀ v ∈ triangleSupport E.pattern.tiles,
 periodDistance true (triangleCenter v) (triangleCenter root) ≤ D+1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_face_coordinate_width_of_centroid_bounds`

```lean
theorem planarHistory_face_coordinate_width_of_centroid_bounds (φ : PlanarFootprintReference)
 (center: DiagonalPoint) (r: ℝ) (q s: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces φ.spin) (hs: s ∈ orientedReferenceFaces φ.spin)
 (hqb: periodDistance true (triangleCenter (SosFinitePlanarHistory.faceTile q).1) center ≤ r)
 (hsb: periodDistance true (triangleCenter (SosFinitePlanarHistory.faceTile s).1) center ≤ r)
 (j: Fin 3):
 |(cubeCoord q.1.1 j: ℝ) - (cubeCoord s.1.1 j: ℝ)| ≤ 30*r+31
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
