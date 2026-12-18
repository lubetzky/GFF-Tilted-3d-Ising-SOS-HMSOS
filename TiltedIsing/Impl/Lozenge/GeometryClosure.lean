-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryTube

/-!
# Area added by tiling closure

The orthonormal chart below realizes the diagonal-plane geometry of §2 [`sec:tetris`].
It lets the Euclidean boundary-layer estimate be applied to the actual closed lozenges
in §3.1.2 [`sec:fattening`], without assigning a second geometry to the honeycomb graph.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Metric Set

/-- An orthonormal chart for the diagonal plane, §2 [`sec:tetris`]. Its squared distance
is the quadratic form derived from the projection `Υ` in `GeometryPaths`. -/
noncomputable def diagonalEuclidean (p : DiagonalPoint) : GeometryPlane :=
  !₂[(2 * p.1 - p.2) / Real.sqrt 6, p.2 / Real.sqrt 2]

/-- The orthonormal chart induces exactly the triangular metric. -/
theorem diagonalEuclidean_dist_sq (p q : DiagonalPoint) :
    dist (diagonalEuclidean p) (diagonalEuclidean q) ^ 2 = triangularDistanceSq p q := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [diagonalEuclidean, Fin.sum_univ_succ, triangularDistanceSq]
  have h6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn6 : Real.sqrt 6 ≠ 0 := by positivity
  have hn2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [h6, h2]
  ring

/-- Every point in the Euclidean plane has diagonal coordinates. -/
theorem diagonalEuclidean_surjective : Function.Surjective diagonalEuclidean := by
  intro z
  refine ⟨((Real.sqrt 6 * z 0 + Real.sqrt 2 * z 1) / 2, Real.sqrt 2 * z 1), ?_⟩
  ext i
  fin_cases i <;> simp [diagonalEuclidean]
  field_simp
  ring

/-- The chart identifies the already defined triangular balls with ordinary Euclidean balls. -/
theorem diagonalEuclidean_preimage_ball (c : DiagonalPoint) (R : ℝ) :
    diagonalEuclidean ⁻¹' ball (diagonalEuclidean c) R = triangularBall c R := by
  ext x
  change dist (diagonalEuclidean x) (diagonalEuclidean c) < R ↔
    0 < R ∧ triangularDistanceSq x c < R ^ 2
  rw [← diagonalEuclidean_dist_sq]
  constructor
  · intro h
    have hR : 0 < R := lt_of_le_of_lt dist_nonneg h
    exact ⟨hR, (sq_lt_sq₀ dist_nonneg hR.le).mpr h⟩
  · rintro ⟨hR, h⟩
    exact (sq_lt_sq₀ dist_nonneg hR.le).mp h

/-- A lozenge in the honeycomb has Euclidean diameter less than eight.
The deliberately generous bound is uniform in its position and orientation. -/
theorem lozengeRegion_dist_lt_eight {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) {x y : DiagonalPoint}
    (hx : x ∈ lozengeRegion e) (hy : y ∈ lozengeRegion e) :
    dist (diagonalEuclidean x) (diagonalEuclidean y) < 8 := by
  have hc := honeycomb_edge_canonical he
  let p := tileBlackAnchor e
  let i := edgeOrientation e.1 e.2
  have hxy : |x.1 - y.1| ≤ 4 ∧ |x.2 - y.2| ≤ 4 := by
    have hx' : x ∈ lozengeRegion (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) := by
      rcases hc with h | h
      · rw [h] at hx
        exact hx
      · rw [h] at hx
        simpa only [lozengeRegion, Set.union_comm] using hx
    have hy' : y ∈ lozengeRegion (blackVertex p, whiteVertex (honeycombNeighborCoord p i)) := by
      rcases hc with h | h
      · rw [h] at hy
        exact hy
      · rw [h] at hy
        simpa only [lozengeRegion, Set.union_comm] using hy
    have hxb := lozengeRegion_coordinate_bounds p i x hx'
    have hyb := lozengeRegion_coordinate_bounds p i y hy'
    obtain ⟨hx0, hx1⟩ := abs_le.mp hxb.1
    obtain ⟨hx2, hx3⟩ := abs_le.mp hxb.2
    obtain ⟨hy0, hy1⟩ := abs_le.mp hyb.1
    obtain ⟨hy2, hy3⟩ := abs_le.mp hyb.2
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have hsx : (x.1 - y.1) ^ 2 ≤ 16 := by nlinarith [sq_abs (x.1 - y.1), abs_nonneg (x.1 - y.1)]
  have hsy : (x.2 - y.2) ^ 2 ≤ 16 := by nlinarith [sq_abs (x.2 - y.2), abs_nonneg (x.2 - y.2)]
  have hd := diagonalEuclidean_dist_sq x y
  dsimp [triangularDistanceSq] at hd
  nlinarith [sq_nonneg (x.1 - y.1 + (x.2 - y.2)),
    dist_nonneg (x := diagonalEuclidean x) (y := diagonalEuclidean y)]

/-- The actual tiling closure in orthonormal coordinates, §3.1.2 [`sec:fattening`].
The tile selection is the existing `tilingClosure`, applied to the preimage of the region. -/
noncomputable def euclideanTilingClosure (φ : Set (HexVertex × HexVertex))
    (A : Set GeometryPlane) : Set GeometryPlane :=
  diagonalEuclidean '' coveredRegion (tilingClosure φ (diagonalEuclidean ⁻¹' A))

/-- Bounded tile diameter places the tiling closure in a fixed neighborhood, §3.1.2 [`sec:fattening`]. -/
theorem euclideanTilingClosure_subset (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (A : Set GeometryPlane) :
    euclideanTilingClosure φ A ⊆ thickening 8 A := by
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨heφ, harea⟩ := he
  have hne : (lozengeRegion e ∩ diagonalEuclidean ⁻¹' A).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, diagonalArea] at harea
  obtain ⟨y, hye, hyA⟩ := hne
  exact mem_thickening_iff.mpr
    ⟨diagonalEuclidean y, hyA, lozengeRegion_dist_lt_eight (hφ.1 e heφ) hxe hye⟩

/-- Subtracting the original area from the outer estimate, including infinite area. -/
theorem ballUnion_outer_shell (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) :
    volume (thickening t (ballUnion centers R) \ ballUnion centers R) ≤
      ENNReal.ofReal (2 * t / R + (t / R) ^ 2) * volume (ballUnion centers R) := by
  by_cases ht0 : t = 0
  · simp [ht0, thickening]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hk : 0 < ENNReal.ofReal (2 * t / R + (t / R) ^ 2) := by positivity
  by_cases htop : volume (ballUnion centers R) = ⊤
  · simp [htop, ENNReal.mul_top hk.ne']
  have hmeas : MeasurableSet (ballUnion centers R) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  apply (measure_sdiff_le_iff_le_add hmeas.nullMeasurableSet
    (self_subset_thickening htpos _) htop).mpr
  have hcoef : ENNReal.ofReal ((1 + t / R) ^ 2) =
      1 + ENNReal.ofReal (2 * t / R + (t / R) ^ 2) := by
    rw [show (1 + t / R) ^ 2 = 1 + (2 * t / R + (t / R) ^ 2) by ring,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
  simpa only [hcoef, add_mul, one_mul] using ballUnion_outer_boundary centers hR ht

/-- `lem:class-unions#closure-area`, §3.1.2 [`sec:fattening`]. Both boundary layers cost at most
`C t/R` of the original area for `t ≤ R/2`. Tiling closure is taken on the existing
honeycomb carrier and has area excess at most `C/R`; area is measured in orthonormal
coordinates. The constant is absolute and the family of centers may be arbitrary. -/
theorem sixUnions_closureArea :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ centers : Set GeometryPlane,
      (∀ t : ℝ, 0 ≤ t → t ≤ R / 2 →
        volume (ballUnion centers R \ innerCore (ballUnion centers R) t) ≤
          ENNReal.ofReal (C * t / R) * volume (ballUnion centers R) ∧
        volume (thickening t (ballUnion centers R) \ ballUnion centers R) ≤
          ENNReal.ofReal (C * t / R) * volume (ballUnion centers R)) ∧
      (∀ φ : Set (HexVertex × HexVertex), IsPerfectHoneycombMatching φ →
        euclideanTilingClosure φ (ballUnion centers R) ⊆ thickening C (ballUnion centers R) ∧
        volume (euclideanTilingClosure φ (ballUnion centers R) \ ballUnion centers R) ≤
          ENNReal.ofReal (C / R) * volume (ballUnion centers R)) := by
  refine ⟨48, by norm_num, ?_⟩
  intro R hR centers
  have hRpos : 0 < R := by linarith
  constructor
  · intro t ht htR
    have hq : 0 ≤ t / R := div_nonneg ht hRpos.le
    have hq1 : t / R ≤ 1 / 2 := (div_le_iff₀ hRpos).mpr (by linarith)
    constructor
    · apply (ballUnion_inner_boundary centers hRpos ht (by linarith)).trans
      gcongr
      nlinarith
    · apply (ballUnion_outer_shell centers hRpos ht).trans
      gcongr
      have heq : 48 * t / R = 48 * (t / R) := by ring
      rw [heq]
      have heq' : 2 * t / R = 2 * (t / R) := by ring
      rw [heq']
      nlinarith
  · intro φ hφ
    have hsub := euclideanTilingClosure_subset φ hφ (ballUnion centers R)
    refine ⟨hsub.trans (thickening_mono (by norm_num : (8 : ℝ) ≤ 48) _), ?_⟩
    apply (measure_mono (Set.sdiff_subset_sdiff_left hsub)).trans
    apply (ballUnion_outer_shell centers hRpos (by norm_num : (0 : ℝ) ≤ 8)).trans
    gcongr
    have hinv : 0 < 1 / R := by positivity
    have hinv2 : 1 / R ≤ 1 / 2 := (div_le_iff₀ hRpos).mpr (by linarith)
    have heq : 2 * 8 / R + (8 / R) ^ 2 = 16 * (1 / R) + 64 * (1 / R) ^ 2 := by ring
    have heq' : 48 / R = 48 * (1 / R) := by ring
    rw [heq, heq']
    nlinarith

/-!
## `lem:class-unions#closure-area`, §3.1.2 [`sec:fattening`]

```lean
theorem sixUnions_closureArea :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ centers : Set GeometryPlane,
      (∀ t : ℝ, 0 ≤ t → t ≤ R / 2 →
        volume (ballUnion centers R \ innerCore (ballUnion centers R) t) ≤
          ENNReal.ofReal (C * t / R) * volume (ballUnion centers R) ∧
        volume (thickening t (ballUnion centers R) \ ballUnion centers R) ≤
          ENNReal.ofReal (C * t / R) * volume (ballUnion centers R)) ∧
      (∀ φ : Set (HexVertex × HexVertex), IsPerfectHoneycombMatching φ →
        euclideanTilingClosure φ (ballUnion centers R) ⊆ thickening C (ballUnion centers R) ∧
        volume (euclideanTilingClosure φ (ballUnion centers R) \ ballUnion centers R) ≤
          ENNReal.ofReal (C / R) * volume (ballUnion centers R))
```

- Absolute constant: `∃ C : ℝ, 1 ≤ C`, before all geometric data.
- Standing radius restriction: `∀ R : ℝ, 2 ≤ R`, from the enclosing lemma's
  `2 ≤ l ≤ R/C` with its absolute constant at least one.
- Union of radius-R balls: `ballUnion centers R`; the centers are arbitrary, so
  in particular they may be finite, with no multiplicity or nonemptiness restriction.
- Boundary-layer range: `∀ t`, `0 ≤ t`, `t ≤ R / 2`.
- Inner layer: the first volume inequality, with coefficient `C * t / R`.
- Outer layer: the second volume inequality, using the open thickening convention
  of the boundary-layer theorem.
- Tiles: `φ` with `IsPerfectHoneycombMatching φ`, on the honeycomb carrier.
- Bounded tile diameter: proved internally by `lozengeRegion_dist_lt_eight`, rather
  than added as a premise.
- Bounded neighborhood: `euclideanTilingClosure ... ⊆ thickening C ...`.
- Added area: the final set-difference volume inequality, with coefficient `C / R`.
- Euclidean area: `volume` after `diagonalEuclidean`; the chart's metric is justified
  by `diagonalEuclidean_dist_sq` and `triangularDistanceSq_eq_projection`. The chart
  is onto (`diagonalEuclidean_surjective`) and identifies the balls exactly
  (`diagonalEuclidean_preimage_ball`). Tile selection uses the existing
  positive-area `tilingClosure`, pulled back along that chart.
-/

end TiltedIsing.Impl.Lozenge
