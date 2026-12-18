-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationBallChart
public import TiltedIsing.Impl.RG.TorusFatTransformationCoverage
public import TiltedIsing.Impl.Lozenge.GeometryClosure
public import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
public import TiltedIsing.Impl.Lozenge.GeometryTorusBoundaryCut

import Mathlib.Tactic

/-! # Fat-ball cores in the finite cut-open matching

The proof of Lemma 5.14 [`lem:torus-entropy-patches`] and the final source-route carrier instruction: a ball core
which stays well inside the cut is covered by the finite planar matching of
edge-orbit representatives. The margin uses the proved uniform lozenge
diameter bound; it is absorbed into the source's `O(R/n)` cut loss.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge

/-- A fat-ball core away from the translated cut is contained in the finite
planar region of the cut-open representative matching (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
The extra margin `10` is a fixed geometric constant: a point of a lozenge is
within `8` of its black anchor and the black triangle centroid is within `2`
of that anchor. -/
theorem rgTorusCutOpenPlanar_ballCore_subset
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (P : RGTorusPattern T) (R : {x : ℝ // 0 < x})
    (q : DiagonalPoint)
    (hqcell : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ (R.1 + 10))
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (x : DiagonalPoint) (hxball : x ∈ triangularBall q R.1)
    (hxcovered : rgTorusProjection T x ∈ rgTorusCoveredRegion T P) :
    x ∈ coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _) := by
  classical
  change (∃ e ∈ P.1, ∃ p : HexCoord,
    quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
      rgTorusProjection T x ∈ rgTorusProjection T ''
        lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)) at hxcovered
  obtain ⟨e, he, p, hblackClass, hxImage⟩ := hxcovered
  obtain ⟨y, hyregion, hproj⟩ := hxImage
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom := by
    exact QuotientAddGroup.eq_iff_sub_mem.mp hproj.symm
  obtain ⟨t, ht, hmap⟩ := AddSubgroup.mem_map.mp hperiod
  have hreal : realHex t = x - y := by
    simpa [realHexHom] using hmap
  have hytranslate : y + realHex t = x := by
    rw [hreal]
    abel
  let e₀ : HexVertex × HexVertex :=
    (blackVertex p, lozengeNeighbor (blackVertex p) e.2)
  let eLift := translatedEdge t e₀
  have hxLift : x ∈ lozengeRegion eLift := by
    rw [← hytranslate]
    exact (lozengeRegion_translate_mem t e₀ y).mpr (by simpa [e₀] using hyregion)
  have hadj₀ : honeycomb.Adj e₀.1 e₀.2 := by
    change honeycomb.Adj (blackVertex p) (lozengeNeighbor (blackVertex p) e.2)
    exact (honeycomb_adj_black_iff p _).mpr ⟨e.2, rfl⟩
  have hb : translateHex t (blackVertex p) = blackVertex (p + t) := by
    rcases p with ⟨p₁, p₂⟩
    rcases t with ⟨t₁, t₂⟩
    rfl
  have hw : translateHex t (lozengeNeighbor (blackVertex p) e.2) =
      lozengeNeighbor (blackVertex (p + t)) e.2 := by
    rw [← lozengeNeighbor_translate, hb]
  have hadjLift : honeycomb.Adj eLift.1 eLift.2 := by
    change honeycomb.Adj (translateHex t (blackVertex p))
      (translateHex t (lozengeNeighbor (blackVertex p) e.2))
    rw [hb, hw]
    exact (honeycomb_adj_black_iff (p + t) _).mpr ⟨e.2, rfl⟩
  have hanchor : latticePoint eLift.1.1 ∈ lozengeRegion eLift :=
    Or.inl (latticePoint_mem_triangleRegion eLift.1)
  have hdiam : dist (diagonalEuclidean x)
      (diagonalEuclidean (latticePoint eLift.1.1)) < 8 :=
    lozengeRegion_dist_lt_eight hadjLift hxLift hanchor
  have hblack : eLift.1.2 = true := by
    change (translateHex t e₀.1).2 = true
    simp [e₀, translateHex, blackVertex]
  have hoff : periodDistance true (triangleCenter eLift.1)
      (latticePoint eLift.1.1) < 2 := by
    norm_num [periodDistance, triangularDistanceSq, triangleCenter,
      latticePoint, blackVertex, hblack]
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hoff' : dist (diagonalEuclidean (triangleCenter eLift.1))
      (diagonalEuclidean (latticePoint eLift.1.1)) < 2 := by
    simpa [periodDistance_eq_orthonormal_dist] using hoff
  have hcenterXdist : dist (diagonalEuclideanEquiv (triangleCenter eLift.1))
      (diagonalEuclideanEquiv x) < 10 := by
    calc
      dist (diagonalEuclideanEquiv (triangleCenter eLift.1))
          (diagonalEuclideanEquiv x) ≤
          dist (diagonalEuclideanEquiv (triangleCenter eLift.1))
              (diagonalEuclideanEquiv (latticePoint eLift.1.1)) +
            dist (diagonalEuclideanEquiv (latticePoint eLift.1.1))
              (diagonalEuclideanEquiv x) :=
        dist_triangle _ _ _
      _ < 2 + 8 := add_lt_add hoff' (by simpa [dist_comm] using hdiam)
      _ = 10 := by norm_num
  have hcenterX : periodDistance true (triangleCenter eLift.1) x < 10 := by
    rw [periodDistance_eq_orthonormal_dist]
    simpa [diagonalEuclideanEquiv_apply] using hcenterXdist
  have hxq : periodDistance true x q < R.1 :=
    (mem_triangularBall_iff_periodDistance R.2).mp hxball
  have hqx : periodDistance true q x < R.1 := by
    have h := hxq
    rw [periodDistance_eq_orthonormal_dist] at h
    simpa [periodDistance_eq_orthonormal_dist, dist_comm] using h
  have htri : periodDistance true q (triangleCenter eLift.1) ≤
      periodDistance true q x + periodDistance true x (triangleCenter eLift.1) := by
    rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist,
      periodDistance_eq_orthonormal_dist]
    exact dist_triangle _ _ _
  have hcenterX' : periodDistance true x (triangleCenter eLift.1) < 10 := by
    have h := hcenterX
    rw [periodDistance_eq_orthonormal_dist] at h
    simpa [periodDistance_eq_orthonormal_dist, dist_comm] using h
  have hcenterq : periodDistance true q (triangleCenter eLift.1) < R.1 + 10 :=
    lt_of_le_of_lt htri (add_lt_add hqx hcenterX')
  have hcenterqSymm : periodDistance true (triangleCenter eLift.1) q < R.1 + 10 := by
    have h := hcenterq
    rw [periodDistance_eq_orthonormal_dist] at h
    simpa [periodDistance_eq_orthonormal_dist, dist_comm] using h
  have hcenterball : triangleCenter eLift.1 ∈ triangularBall q (R.1 + 10) :=
    (mem_triangularBall_iff_periodDistance (by linarith [R.2])).mpr hcenterqSymm
  have hcenterCell := rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer
    T τ a b (R.1 + 10) (by linarith [R.2]) hphase q hqcell hfar hcenterball
  have hcenterHalf : triangleCenter eLift.1 ∈ rgTorusHalfOpenCutCell T a b := by
    rcases hcenterCell with ⟨h₁, h₁', h₂, h₂'⟩
    exact ⟨⟨h₁.le, h₁'⟩, ⟨h₂.le, h₂'⟩⟩
  let f := rgTorusCutOpenEdgeLift T a b e
  have hspec := rgTorusCutOpenEdgeLift_spec T a b e
  have hclassLift : quotientHex (rgPeriodLattice T.basis) eLift.1 = e.1.1 := by
    dsimp [eLift, translatedEdge, e₀]
    rw [quotientHex_translate_period ht]
    exact hblackClass
  have hprojCenters : rgTorusProjection T (triangleCenter eLift.1) =
      rgTorusProjection T (triangleCenter f.1) :=
    rgTorusProjection_triangleCenter_eq_of_quotientHex_eq T eLift.1 f.1
      (hclassLift.trans hspec.2.1.symm)
  have hfCenter : triangleCenter f.1 ∈ rgTorusHalfOpenCutCell T a b := hspec.1
  have hcentersEq : triangleCenter eLift.1 = triangleCenter f.1 :=
    (rgTorusProjection_injOn_halfOpenCutCell T a b)
      hcenterHalf hfCenter hprojCenters
  have hcenterDistSymm : periodDistance true (triangleCenter eLift.1) q ≤ R.1 + 10 :=
    hcenterqSymm.le
  have hfcenterDist : periodDistance true (triangleCenter f.1) q ≤ R.1 + 10 := by
    rw [← hcentersEq]
    exact hcenterDistSymm
  have hvertices : eLift.1 = f.1 :=
    rgTorusChart_triangle_injective T H (R.1 + 10) hH hshape hsmall q
      eLift.1 f.1 hcenterDistSymm hfcenterDist hprojCenters
  have hedges : eLift = f := by
    apply Prod.ext hvertices
    have hfirst : translateHex t (blackVertex p) = f.1 := by
      simpa [eLift, translatedEdge, e₀] using hvertices
    change translateHex t (lozengeNeighbor (blackVertex p) e.2) =
      lozengeNeighbor f.1 e.2
    rw [← lozengeNeighbor_translate, hfirst]
  change x ∈ coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)
  rw [coveredRegion]
  apply Set.mem_iUnion₂.mpr
  refine ⟨f, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
  rw [hedges] at hxLift
  exact hxLift

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusCutOpenPlanar_ballCore_subset`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanar_ballCore_subset
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (P : RGTorusPattern T) (R : {x : ℝ // 0 < x})
    (q : DiagonalPoint)
    (hqcell : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ (R.1 + 10))
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (x : DiagonalPoint) (hxball : x ∈ triangularBall q R.1)
    (hxcovered : rgTorusProjection T x ∈ rgTorusCoveredRegion T P) :
    x ∈ coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)
```

* Torus and bounded shape: `T`, `H`, `hH`, and `hshape` are the local chart data.
* Translated cut and its real representatives: `τ`, `a`, `b`, and `hphase` specify the selected fundamental cell.
* Pattern and ball radius: `P` and positive `R` index the finite cut-open edge representatives and the source fat-ball core.
* Deep centre: `q`, `hqcell`, and `hfar` put the centre in the open cell, farther than `R+10` from its boundary.
* Locality scale: `hsmall` ensures quotient triangle labels are injective on this radius.
* Ball point and covered torus region: `x`, `hxball`, and `hxcovered` say the point is in the core and in the quotient pattern support.
* Conclusion: the point belongs to the planar covered region of the finite edge-orbit matching.
* Source mapping: finite lifted matching and radius-`R` ball cores, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/
