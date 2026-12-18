-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiftGeometry
public import TiltedIsing.Impl.Sos.PlanarHistoryLiftAlignment
public import TiltedIsing.Impl.Lozenge.GeometryProximity

/-! # Actual tube proximity for the intrinsic selected-pattern test

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Positive-area closure
adds only a fixed lozenge diameter to the source open-ball radius.
The bound uses full finite center carriers, including all slice tiles.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The diagonal distance is exactly Euclidean distance in the
orthonormal source chart. -/
theorem planarHistory_periodDistance_eq_dist (x y : DiagonalPoint) :
    periodDistance true x y = dist (diagonalEuclidean x) (diagonalEuclidean y) := by
  change Real.sqrt (triangularDistanceSq x y) = _
  rw [← diagonalEuclidean_dist_sq, Real.sqrt_sq (dist_nonneg)]

/-- The actual lozenge center is within one of the first triangle
centroid, uniformly over every containing planar reference. -/
theorem planarHistory_tileCenter_centroid_distance (φ : PlanarFootprintReference)
    (e : HexVertex × HexVertex) (he : e ∈ φ.tiling) :
    dist (diagonalEuclidean (lozengeCenter e)) (diagonalEuclidean (triangleCenter e.1)) ≤ 1 := by
  let a : φ.tiling := ⟨e, he⟩
  let q : OrientedReferenceFace := ((φ.face a).1, true)
  have htile : SosFinitePlanarHistory.faceTile q = e := φ.face_edge a
  have hh := planarHistory_faceCenter_centroid_distance q
  rw [planarHistory_faceCenter_coordinates, htile, planarHistory_periodDistance_eq_dist] at hh
  exact hh

/-- Every tile of the positive-area tube is within `R+9` of some actual
center tile, using the complete first triangle centroids. -/
theorem planarHistory_tube_centroid_proximity (φ : PlanarFootprintReference)
    (J : Finset (HexVertex × HexVertex)) (hJ : (J : Set _) ⊆ φ.tiling)
    (R : ℝ) (e : HexVertex × HexVertex)
    (he : e ∈ tilingClosure φ.tiling
      (triangularBallUnion (lozengeCenter '' (J : Set _)) R)) :
    ∃ a ∈ J, periodDistance true (triangleCenter e.1) (triangleCenter a.1) < R + 9 := by
  obtain ⟨heφ, x, hxe, hxb⟩ :=
    (mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ R) e).mp he
  obtain ⟨z, ⟨a, ha, rfl⟩, hball⟩ := hxb
  have hxR : dist (diagonalEuclidean x) (diagonalEuclidean (lozengeCenter a)) < R := by
    rw [← diagonalEuclidean_preimage_ball] at hball
    exact hball
  have hecenter : triangleCenter e.1 ∈ lozengeRegion e :=
    Or.inl (triangleCenter_mem_region e.1)
  have he8 := lozengeRegion_dist_lt_eight (φ.isPerfectMatching.1 e heφ) hecenter hxe
  have ha1 := planarHistory_tileCenter_centroid_distance φ a (hJ ha)
  refine ⟨a, ha, ?_⟩
  rw [planarHistory_periodDistance_eq_dist]
  have ht₁ := dist_triangle (diagonalEuclidean (triangleCenter e.1)) (diagonalEuclidean x)
    (diagonalEuclidean (lozengeCenter a))
  have ht₂ := dist_triangle (diagonalEuclidean (triangleCenter e.1))
    (diagonalEuclidean (lozengeCenter a)) (diagonalEuclidean (triangleCenter a.1))
  linarith

/-- Tube closure preserves a common centroid-ball bound up to the source
radius and a fixed lattice constant, for both endpoints of every tile. -/
theorem planarHistory_tube_centroid_bounds (φ : PlanarFootprintReference)
    (J : Finset (HexVertex × HexVertex)) (hJ : (J : Set _) ⊆ φ.tiling)
    (center : DiagonalPoint) (r R : ℝ)
    (hb : ∀ a ∈ J, periodDistance true (triangleCenter a.1) center ≤ r)
    (e : HexVertex × HexVertex)
    (he : e ∈ tilingClosure φ.tiling
      (triangularBallUnion (lozengeCenter '' (J : Set _)) R)) :
    periodDistance true (triangleCenter e.1) center < r + R + 9 ∧
      periodDistance true (triangleCenter e.2) center < r + R + 10 := by
  obtain ⟨a, ha, hdist⟩ := planarHistory_tube_centroid_proximity φ J hJ R e he
  have ht := periodDistance_diagonal_triangle (triangleCenter e.1) (triangleCenter a.1) center
  have hfirst : periodDistance true (triangleCenter e.1) center < r + R + 9 := by
    linarith [hb a ha]
  have hstep := honeycomb_triangleCenter_step (φ.isPerfectMatching.1 e he.1)
  have ht' := periodDistance_diagonal_triangle (triangleCenter e.2) (triangleCenter e.1) center
  exact ⟨hfirst, by linarith⟩

/-- The actual quotient tile projection is injective on any one planar
reference inside an embedded common centroid ball. -/
theorem planarHistory_tileProjection_injOn_centroidBall {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (A : Set (HexVertex × HexVertex))
    (hA : A ⊆ φ.tiling) (center : DiagonalPoint) (r : ℝ)
    (hr : 6*r < (n : ℝ))
    (hb : ∀ e ∈ A, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) A := by
  intro e he f hf hef
  let black (g : HexVertex × HexVertex) := if g.1.2 then g.1 else g.2
  have heb := hb e he
  have hfb := hb f hf
  have hblack : black e = black f := by
    apply quotientHex_injOn_centerBall center r hr
    · dsimp [black]; split
      · exact heb.1
      · exact heb.2
    · dsimp [black]; split
      · exact hfb.1
      · exact hfb.2
    · exact congrArg Prod.fst hef
  obtain ⟨g, hg, hu⟩ := φ.isPerfectMatching.2 (black e)
  have he' : black e = e.1 ∨ black e = e.2 := by dsimp [black]; split <;> simp_all
  have hf' : black f = f.1 ∨ black f = f.2 := by dsimp [black]; split <;> simp_all
  exact (hu e ⟨hA he, he'⟩).trans (hu f ⟨hA hf, hblack ▸ hf'⟩).symm

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryTubeBounds

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodDistance_eq_dist`

```lean
theorem planarHistory_periodDistance_eq_dist (x y: DiagonalPoint):
 periodDistance true x y = dist (diagonalEuclidean x) (diagonalEuclidean y)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tileCenter_centroid_distance`

```lean
theorem planarHistory_tileCenter_centroid_distance (φ : PlanarFootprintReference)
 (e: HexVertex × HexVertex) (he: e ∈ φ.tiling):
 dist (diagonalEuclidean (lozengeCenter e)) (diagonalEuclidean (triangleCenter e.1)) ≤ 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tube_centroid_proximity`

```lean
theorem planarHistory_tube_centroid_proximity (φ : PlanarFootprintReference)
 (J: Finset (HexVertex × HexVertex)) (hJ: (J: Set _) ⊆ φ.tiling)
 (R: ℝ) (e: HexVertex × HexVertex)
 (he: e ∈ tilingClosure φ.tiling
 (triangularBallUnion (lozengeCenter '' (J: Set _)) R)):
 ∃ a ∈ J, periodDistance true (triangleCenter e.1) (triangleCenter a.1) < R + 9
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tube_centroid_bounds`

```lean
theorem planarHistory_tube_centroid_bounds (φ : PlanarFootprintReference)
 (J: Finset (HexVertex × HexVertex)) (hJ: (J: Set _) ⊆ φ.tiling)
 (center: DiagonalPoint) (r R: ℝ)
 (hb: ∀ a ∈ J, periodDistance true (triangleCenter a.1) center ≤ r)
 (e: HexVertex × HexVertex)
 (he: e ∈ tilingClosure φ.tiling
 (triangularBallUnion (lozengeCenter '' (J: Set _)) R)):
 periodDistance true (triangleCenter e.1) center < r + R + 9 ∧
 periodDistance true (triangleCenter e.2) center < r + R + 10
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_tileProjection_injOn_centroidBall`

```lean
theorem planarHistory_tileProjection_injOn_centroidBall {n Θ₁ Θ₂ : ℕ+}
 (φ : PlanarFootprintReference) (A: Set (HexVertex × HexVertex))
 (hA: A ⊆ φ.tiling) (center: DiagonalPoint) (r: ℝ)
 (hr: 6*r < (n: ℝ))
 (hb: ∀ e ∈ A, periodDistance true (triangleCenter e.1) center ≤ r ∧
 periodDistance true (triangleCenter e.2) center ≤ r):
 Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) A
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
