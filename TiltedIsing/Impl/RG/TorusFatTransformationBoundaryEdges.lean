-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationCoverage
public import TiltedIsing.Impl.RG.PropFermionInput
public import TiltedIsing.Impl.RG.TorusFatTransformationBallChart
public import TiltedIsing.Impl.RG.TorusFatTransformationCutLift
public import TiltedIsing.Impl.RG.TorusFatTransformationLocality
public import TiltedIsing.Impl.Lozenge.GeometryTorusBoundaryCut
public import TiltedIsing.Impl.Lozenge.GeometryClosure

/-! # Counting cut-near lifted edges

The finite cut-open matching has at most as many edges with black centers
within a fixed strip of the cut as there are lost quotient support vertices.
The proof uses the black endpoint injection of the torus matching. Each
such edge contributes at most one lozenge area, bounded by the existing
planar area estimate (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge MeasureTheory

/-- The finite lifted pattern edges whose black triangle centers lie in the
width-`L` cut layer (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
noncomputable def rgTorusCutOpenNearBoundaryEdges (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) (τ : TorusCutPhase) (L : ℝ) :
    Finset (HexVertex × HexVertex) := by
  classical
  exact (rgTorusCutOpenPlanarEdges T a b P).filter fun e =>
    triangleCenter e.1 ∈ torusCutBoundaryLayer T.basis τ L

/-- The lifted lozenges that meet both sides of the translated open cut. -/
noncomputable def rgTorusCutOpenCrossingEdges (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) : Finset (HexVertex × HexVertex) := by
  classical
  exact (rgTorusCutOpenPlanarEdges T a b P).filter fun e =>
    ¬ lozengeRegion e ⊆ rgTorusOpenCutCell T a b

/-- If a lifted lozenge crosses the open cut cell, its black center lies in
the fixed-width cut layer. A point of the lozenge is within eight of a
lattice corner, and the black centroid is within two of that corner
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenEdge_center_near_boundary_of_crossing
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (e : HexVertex × HexVertex)
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hcross : ¬ lozengeRegion e ⊆ rgTorusOpenCutCell T a b) :
    triangleCenter e.1 ∈ torusCutBoundaryLayer T.basis τ 10 := by
  classical
  obtain ⟨g, hg, hge⟩ := Finset.mem_image.mp he
  subst e
  have hspec := rgTorusCutOpenEdgeLift_spec T a b g
  have hadj := rgTorusCutOpenEdgeLift_adj T a b g
  by_contra hfar
  have hproject :
      rgTorusProjection T (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) ∉
        rgTorusCutBoundaryNeighborhood T τ 10 :=
    rgTorusProjection_not_mem_cutBoundaryNeighborhood_of_rep_not_boundaryLayer
      T τ 10 (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) hfar
  let z := rgTorusProjection T
    (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1)
  have hphasePair : ((a : UnitAddCircle), (b : UnitAddCircle)) = τ :=
    Prod.ext hphase.1 hphase.2
  have hopenLift : rgTorusHalfOpenCutLift T a b z ∈
      rgTorusOpenCutCell T a b := by
    apply rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood T a b 10
      (by norm_num) z
    rw [hphasePair]
    simpa [z] using hproject
  have hhalfLift := rgTorusHalfOpenCutLift_mem T a b z
  have hhalfCenter : triangleCenter (rgTorusCutOpenEdgeLift T a b g).1 ∈
      rgTorusHalfOpenCutCell T a b := hspec.1
  have hprojLift : rgTorusProjection T (rgTorusHalfOpenCutLift T a b z) =
      rgTorusProjection T (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) := by
    simpa [z] using rgTorusHalfOpenCutLift_projection T a b z
  have hliftEq : rgTorusHalfOpenCutLift T a b z =
      triangleCenter (rgTorusCutOpenEdgeLift T a b g).1 :=
    (rgTorusProjection_injOn_halfOpenCutCell T a b)
      hhalfLift hhalfCenter hprojLift
  have hcenterOpen : triangleCenter (rgTorusCutOpenEdgeLift T a b g).1 ∈
      rgTorusOpenCutCell T a b := by
    rw [← hliftEq]
    exact hopenLift
  let anchor := latticePoint (rgTorusCutOpenEdgeLift T a b g).1.1
  have hanchor : anchor ∈ lozengeRegion (rgTorusCutOpenEdgeLift T a b g) := by
    change anchor ∈ triangleRegion (rgTorusCutOpenEdgeLift T a b g).1 ∪ _
    exact Set.mem_union_left _ (latticePoint_mem_triangleRegion
      (rgTorusCutOpenEdgeLift T a b g).1)
  have hcolor : (rgTorusCutOpenEdgeLift T a b g).1.2 = true := by
    have h := congrArg Prod.snd hspec.2.1
    have hcolor' : (rgTorusCutOpenEdgeLift T a b g).1.2 = g.1.1.2 := by
      simpa [quotientHex] using h
    exact hcolor'.trans g.1.property
  have hanchorCenter : dist (diagonalEuclidean anchor)
      (diagonalEuclidean (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1)) < 2 := by
    have hsq : dist (diagonalEuclidean anchor)
        (diagonalEuclidean (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1)) ^ 2 < 4 := by
      rw [diagonalEuclidean_dist_sq]
      norm_num [anchor, triangleCenter, latticePoint, triangularDistanceSq, hcolor]
    nlinarith [dist_nonneg (x := diagonalEuclidean anchor)
      (y := diagonalEuclidean (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1))]
  have htile : lozengeRegion (rgTorusCutOpenEdgeLift T a b g) ⊆
      triangularBall (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) 10 := by
    intro x hx
    have hdiam := lozengeRegion_dist_lt_eight hadj hx hanchor
    have htri := dist_triangle (diagonalEuclidean x) (diagonalEuclidean anchor)
      (diagonalEuclidean (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1))
    have hdist : dist (diagonalEuclidean x)
        (diagonalEuclidean (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1)) < 10 := by
      linarith
    have hperiod : periodDistance true x
        (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) < 10 := by
      rw [periodDistance_eq_orthonormal_dist]
      simpa [diagonalEuclideanEquiv_apply] using hdist
    exact (mem_triangularBall_iff_periodDistance (by norm_num)).mpr hperiod
  have htileOpen := rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer
    T τ a b 10 (by norm_num) hphase
    (triangleCenter (rgTorusCutOpenEdgeLift T a b g).1) hcenterOpen hfar
  exact hcross (htile.trans htileOpen)

/-!
## Statement — `rgTorusCutOpenEdge_center_near_boundary_of_crossing`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenEdge_center_near_boundary_of_crossing
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (e : HexVertex × HexVertex)
    (he : e ∈ rgTorusCutOpenPlanarEdges T a b P)
    (hcross : ¬ lozengeRegion e ⊆ rgTorusOpenCutCell T a b) :
    triangleCenter e.1 ∈ torusCutBoundaryLayer T.basis τ 10
```

* Torus, translated cell and pattern: `T`, `a`, `b`, and `P` specify one finite edge-orbit lift.
* Selected cut phase: `τ` and `hphase` identify the real cell with its boundary phase.
* Crossing lozenge: `e`, `he`, and `hcross` state that the lifted tile is not contained in the open cell.
* Conclusion: its black center is within the fixed radius ten of a cut line.
* Source mapping: the bounded lozenge-crossing contribution after `#boundary-cut`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-- Every lifted lozenge crossing the open cut cell belongs to the
cut-near edge family (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenCrossingEdges_subset_nearBoundary
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2) :
    rgTorusCutOpenCrossingEdges T a b P ⊆
      rgTorusCutOpenNearBoundaryEdges T a b P τ 10 := by
  classical
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heQ, hcross⟩
  exact Finset.mem_filter.mpr ⟨heQ,
    rgTorusCutOpenEdge_center_near_boundary_of_crossing
      T a b P τ hphase e heQ hcross⟩

/-!
## Statement — `rgTorusCutOpenCrossingEdges_subset_nearBoundary`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenCrossingEdges_subset_nearBoundary
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2) :
    rgTorusCutOpenCrossingEdges T a b P ⊆
      rgTorusCutOpenNearBoundaryEdges T a b P τ 10
```

* Torus and cut-open pattern: `T`, `a`, `b`, and `P` determine the edge family.
* Boundary phase: `τ` and `hphase` identify the cut lines.
* Crossing edges: `rgTorusCutOpenCrossingEdges` filters the lozenges not contained in the open cell.
* Conclusion: each crossing edge's black center lies in the width-ten layer, so it belongs to the near-boundary family.
* Source mapping: the bounded contribution from lozenges at the cut, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-- Cut-near lifted lozenges inject into the lost black quotient vertices.
This is the finite matching count bridge from the geometric cut to the
planar lozenge area estimate (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenNearBoundaryEdges_card_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L) :
    (rgTorusCutOpenNearBoundaryEdges T a b P τ L).card ≤
      (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card := by
  classical
  let E := rgTorusCutOpenNearBoundaryEdges T a b P τ L
  let S := torusCutLostVertices T τ L (rgTorusPatternSupport P)
  let f : HexVertex × HexVertex → QuotientHexVertex (rgPeriodLattice T.basis) :=
    fun e => quotientHex (rgPeriodLattice T.basis) e.1
  have hmaps : Set.MapsTo f (E : Set (HexVertex × HexVertex)) (S : Set _) := by
    intro e he
    have hE : e ∈ rgTorusCutOpenPlanarEdges T a b P ∧
        triangleCenter e.1 ∈ torusCutBoundaryLayer T.basis τ L := by
      simpa [E, rgTorusCutOpenNearBoundaryEdges] using he
    obtain ⟨g, hg, hge⟩ := Finset.mem_image.mp hE.1
    subst e
    have hspec := rgTorusCutOpenEdgeLift_spec T a b g
    have hv : quotientHex (rgPeriodLattice T.basis)
        (rgTorusCutOpenEdgeLift T a b g).1 ∈ rgTorusPatternSupport P := by
      rw [hspec.2.1]
      unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
      exact Finset.mem_biUnion.mpr ⟨g, hg, by simp [rgTorusEdgeOrbitSupport]⟩
    have hrep : quotientHex (rgPeriodLattice T.basis)
        (quotientHexRepresentative (rgPeriodLattice T.basis)
          (quotientHex (rgPeriodLattice T.basis)
            (rgTorusCutOpenEdgeLift T a b g).1)) =
          quotientHex (rgPeriodLattice T.basis)
            (rgTorusCutOpenEdgeLift T a b g).1 :=
      quotientHexRepresentative_spec (rgPeriodLattice T.basis)
        (quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b g).1)
    have hlayer := torusCutBoundaryLayer_quotient_eq T.basis
      (rgTorusCutOpenEdgeLift T a b g).1
      (quotientHexRepresentative (rgPeriodLattice T.basis)
        (quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b g).1)) hrep.symm τ L
    have hblackLayer : torusCutVertexLift T
        (quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b g).1) ∈
        torusCutBoundaryLayer T.basis τ L := by
      exact hlayer.mp hE.2
    change f (rgTorusCutOpenEdgeLift T a b g) ∈ S
    simp only [S, torusCutLostVertices, Finset.mem_filter]
    exact ⟨hv, hblackLayer⟩
  have hinj : Set.InjOn f (E : Set (HexVertex × HexVertex)) := by
    intro e he g hg hquot
    have heFin : e ∈ E := Finset.mem_coe.mp he
    have hgFin : g ∈ E := Finset.mem_coe.mp hg
    obtain ⟨e₀, he₀, heEq⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp heFin).1
    obtain ⟨g₀, hg₀, hgEq⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp hgFin).1
    have hspecE := rgTorusCutOpenEdgeLift_spec T a b e₀
    have hspecG := rgTorusCutOpenEdgeLift_spec T a b g₀
    have hquot' := hquot
    rw [← heEq, ← hgEq] at hquot'
    have hcenters : rgTorusProjection T
        (triangleCenter (rgTorusCutOpenEdgeLift T a b e₀).1) =
        rgTorusProjection T
          (triangleCenter (rgTorusCutOpenEdgeLift T a b g₀).1) :=
      rgTorusProjection_triangleCenter_eq_of_quotientHex_eq T
        (rgTorusCutOpenEdgeLift T a b e₀).1
        (rgTorusCutOpenEdgeLift T a b g₀).1 hquot'
    have hcenterEq : triangleCenter (rgTorusCutOpenEdgeLift T a b e₀).1 =
        triangleCenter (rgTorusCutOpenEdgeLift T a b g₀).1 :=
      (rgTorusProjection_injOn_halfOpenCutCell T a b)
        hspecE.1 hspecG.1 hcenters
    have heb : (rgTorusCutOpenEdgeLift T a b e₀).1.2 = true := by
      have h := congrArg Prod.snd hspecE.2.1
      have hcolor : (rgTorusCutOpenEdgeLift T a b e₀).1.2 = e₀.1.1.2 := by
        simpa [quotientHex] using h
      exact hcolor.trans e₀.1.property
    have hgb : (rgTorusCutOpenEdgeLift T a b g₀).1.2 = true := by
      have h := congrArg Prod.snd hspecG.2.1
      have hcolor : (rgTorusCutOpenEdgeLift T a b g₀).1.2 = g₀.1.1.2 := by
        simpa [quotientHex] using h
      exact hcolor.trans g₀.1.property
    have hcoord : (rgTorusCutOpenEdgeLift T a b e₀).1.1 =
        (rgTorusCutOpenEdgeLift T a b g₀).1.1 := by
      apply Prod.ext
      · have h := congrArg (fun z : DiagonalPoint => z.1) hcenterEq
        simpa [triangleCenter, latticePoint, heb, hgb] using h
      · have h := congrArg (fun z : DiagonalPoint => z.2) hcenterEq
        simpa [triangleCenter, latticePoint, heb, hgb] using h
    have hblack : (rgTorusCutOpenEdgeLift T a b e₀).1 =
        (rgTorusCutOpenEdgeLift T a b g₀).1 :=
      Prod.ext hcoord (heb.trans hgb.symm)
    have heLift : rgTorusCutOpenEdgeLift T a b e₀ ∈
        rgTorusCutOpenPlanarEdges T a b P :=
      Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩
    have hgLift : rgTorusCutOpenEdgeLift T a b g₀ ∈
        rgTorusCutOpenPlanarEdges T a b P :=
      Finset.mem_image.mpr ⟨g₀, hg₀, rfl⟩
    have hliftEq := (rgTorusCutOpenPlanarEdges_matching T a b P).2
      (rgTorusCutOpenEdgeLift T a b e₀) heLift
      (rgTorusCutOpenEdgeLift T a b g₀) hgLift
      (Or.inl hblack)
    calc
      e = rgTorusCutOpenEdgeLift T a b e₀ := heEq.symm
      _ = rgTorusCutOpenEdgeLift T a b g₀ := hliftEq
      _ = g := hgEq
  exact Finset.card_le_card_of_injOn f hmaps hinj

/-- The total area of the cut-near lifted lozenges is bounded by twice
their number times the fixed diagonal-area Jacobian (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenNearBoundaryEdges_area_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenNearBoundaryEdges T a b P τ L : Set _)) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card) := by
  have hcount := rgTorusCutOpenNearBoundaryEdges_card_le_lostBlackVertices
    T a b P τ L hL
  have hcast :
      (2 * (rgTorusCutOpenNearBoundaryEdges T a b P τ L).card : ENNReal) ≤
        2 * (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card := by
    exact_mod_cast Nat.mul_le_mul_left 2 hcount
  unfold diagonalArea
  calc
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (rgTorusCutOpenNearBoundaryEdges T a b P τ L).card) :=
          mul_le_mul' le_rfl (volume_coveredRegion_le_two _)
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card) :=
          mul_le_mul' le_rfl hcast

/-- The crossing-lozenge area is bounded by the cut-loss count. -/
theorem rgTorusCutOpenCrossingEdges_area_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card) := by
  have hsubset := rgTorusCutOpenCrossingEdges_subset_nearBoundary
    T a b P τ hphase
  have harea := rgTorusCutOpenNearBoundaryEdges_area_le_lostBlackVertices
    T a b P τ 10 (by norm_num)
  unfold diagonalArea at *
  calc
    ENNReal.ofReal (1 / Real.sqrt 3) *
        volume (coveredRegion (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
        ENNReal.ofReal (1 / Real.sqrt 3) *
          volume (coveredRegion (rgTorusCutOpenNearBoundaryEdges T a b P τ 10 : Set _)) := by
          apply mul_le_mul' le_rfl
          apply measure_mono
          intro x hx
          obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion₂.mpr ⟨e, hsubset he, hx⟩
    _ ≤ _ := harea

/-- A finite cut-open torus pattern has uniformly positive area per lifted
edge: its black-triangle insets are pairwise disjoint (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenPlanarEdges_card_le_volume
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    ENNReal.ofReal (1 / 16) * (rgTorusCutOpenPlanarEdges T a b P).card ≤
      volume (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)) := by
  classical
  let Q := rgTorusCutOpenPlanarEdges T a b P
  have hblack (e : HexVertex × HexVertex) (he : e ∈ Q) : e.1.2 = true := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
    have h := congrArg Prod.snd (rgTorusCutOpenEdgeLift_spec T a b g).2.1
    simpa [quotientHex] using h.trans g.1.property
  have hanchor_eq (e f : HexVertex × HexVertex) (he : e ∈ Q) (hf : f ∈ Q)
      (hcoord : e.1.1 = f.1.1) : e.1 = f.1 := by
    exact Prod.ext hcoord ((hblack e he).trans (hblack f hf).symm)
  have hd : Set.PairwiseDisjoint (Q : Set (HexVertex × HexVertex))
      (fun e : HexVertex × HexVertex => blackInset e.1.1) := by
    intro e he f hf hef
    have heQ : e ∈ Q := Finset.mem_coe.mp he
    have hfQ : f ∈ Q := Finset.mem_coe.mp hf
    apply blackInset_disjoint
    intro hcoord
    have hendpoint := hanchor_eq e f heQ hfQ hcoord
    exact hef ((rgTorusCutOpenPlanarEdges_matching T a b P).2 e heQ f hfQ
      (Or.inl hendpoint))
  have hsubset : (⋃ e : HexVertex × HexVertex,
      ⋃ (_he : e ∈ (Q : Set (HexVertex × HexVertex))), blackInset e.1.1) ⊆
      coveredRegion (Q : Set (HexVertex × HexVertex)) := by
    intro x hx
    obtain ⟨e, he, hxInset⟩ := Set.mem_iUnion₂.mp hx
    have heQ : e ∈ Q := Finset.mem_coe.mp he
    have hvertex : e.1 = blackVertex e.1.1 :=
      Prod.ext rfl (hblack e heQ)
    rw [coveredRegion]
    apply Set.mem_iUnion₂.mpr ⟨e, Finset.mem_coe.mpr heQ, ?_⟩
    change x ∈ triangleRegion e.1 ∪ triangleRegion e.2
    rw [hvertex]
    exact Or.inl (blackInset_subset e.1.1 hxInset)
  calc
    _ = ∑ e ∈ Q, volume (blackInset e.1.1) := by
      simp [Q, volume_blackInset, mul_comm]
    _ = volume (⋃ e ∈ (Q : Set (HexVertex × HexVertex)), blackInset e.1.1) :=
      (measure_biUnion_finset hd (fun e _ =>
        measurableSet_Icc.prod measurableSet_Icc)).symm
    _ ≤ volume (coveredRegion (Q : Set (HexVertex × HexVertex))) := measure_mono hsubset

/-- The boundary lozenges have small area relative to the full cut-open
matching when the cut loses few support vertices (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenCrossingEdges_area_le_fraction
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcut : ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
      δ * (rgTorusPatternSupport P).card) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
      ENNReal.ofReal (64 * δ) * diagonalArea
        (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)) := by
  let Q := rgTorusCutOpenPlanarEdges T a b P
  let J := ENNReal.ofReal (1 / Real.sqrt 3)
  have hQcard : Q.card = P.1.card := by
    simpa [Q] using rgTorusCutOpenPlanarEdges_card T a b P
  have hcountENN :
      (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card ≤
        ENNReal.ofReal δ * (2 * (P.1.card : ENNReal)) := by
    calc
      _ = ENNReal.ofReal
          ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) := by
            simp
      _ ≤ ENNReal.ofReal (δ * (rgTorusPatternSupport P).card) :=
            ENNReal.ofReal_le_ofReal hcut
      _ = ENNReal.ofReal δ * (2 * (P.1.card : ENNReal)) := by
            rw [ENNReal.ofReal_mul hδ, rgTorusPatternSupport_card]
            simp only [rgTorusPatternSize]
            norm_num only [Nat.cast_mul, Nat.cast_ofNat]
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
  have hcross := rgTorusCutOpenCrossingEdges_area_le_lostBlackVertices
    T a b P τ hphase
  have hfinite := rgTorusCutOpenPlanarEdges_card_le_volume T a b P
  have hlow : J * (ENNReal.ofReal (1 / 16) * (Q.card : ENNReal)) ≤
      diagonalArea (coveredRegion (Q : Set (HexVertex × HexVertex))) := by
    unfold diagonalArea
    apply mul_le_mul' le_rfl
    simpa [J, Q] using hfinite
  have hupper : diagonalArea
      (coveredRegion (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
      J * (2 * (ENNReal.ofReal δ * (2 * (P.1.card : ENNReal)))) := by
    calc
      _ ≤ J * (2 *
          (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card) := by
            simpa [J] using hcross
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hcountENN)
  have hfactor : J * (2 * (ENNReal.ofReal δ * (2 * (P.1.card : ENNReal)))) =
      ENNReal.ofReal (64 * δ) *
        (J * (ENNReal.ofReal (1 / 16) * (Q.card : ENNReal))) := by
    rw [hQcard]
    have h64 : ENNReal.ofReal (64 : ℝ) * ENNReal.ofReal (1 / 16) = 4 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    have h64' : (64 : ENNReal) * ENNReal.ofReal (1 / 16) = 4 := by
      simpa using h64
    have hfactorScalar : ENNReal.ofReal (64 * δ) * ENNReal.ofReal (1 / 16) =
        ENNReal.ofReal δ * 4 := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
      rw [show ENNReal.ofReal (64 : ℝ) = 64 by norm_num]
      calc
        64 * ENNReal.ofReal δ * ENNReal.ofReal (1 / 16) =
            ENNReal.ofReal δ * (64 * ENNReal.ofReal (1 / 16)) := by ring
        _ = ENNReal.ofReal δ * 4 := by rw [h64']
    calc
      _ = J * (ENNReal.ofReal δ * 4 * (P.1.card : ENNReal)) := by ring
      _ = ENNReal.ofReal (64 * δ) *
          (J * (ENNReal.ofReal (1 / 16) * (P.1.card : ENNReal))) := by
            rw [← hfactorScalar]
            ring
  calc
    _ ≤ J * (2 * (ENNReal.ofReal δ * (2 * (P.1.card : ENNReal)))) := hupper
    _ = ENNReal.ofReal (64 * δ) *
        (J * (ENNReal.ofReal (1 / 16) * (Q.card : ENNReal))) := hfactor
    _ ≤ ENNReal.ofReal (64 * δ) *
        diagonalArea (coveredRegion (Q : Set (HexVertex × HexVertex))) :=
          mul_le_mul' le_rfl hlow

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusCutOpenNearBoundaryEdges_card_le_lostBlackVertices`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenNearBoundaryEdges_card_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L) :
    (rgTorusCutOpenNearBoundaryEdges T a b P τ L).card ≤
      (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card
```

* Torus, translated cut, and finite pattern: `T`, `a`, `b`, and `P` determine the canonical lifted edge list.
* Cut phase and width: `τ`, `L`, and `hL` specify the lost-vertex boundary layer.
* Near-boundary edges: `rgTorusCutOpenNearBoundaryEdges` filters for black centers in that layer.
* Conclusion: distinct filtered edges have distinct black quotient support vertices, all counted among the lost vertices.
* Source mapping: boundary cut and the boundary lozenges in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusCutOpenNearBoundaryEdges_area_le_lostBlackVertices`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenNearBoundaryEdges_area_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase) (L : ℝ) (hL : 0 ≤ L) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenNearBoundaryEdges T a b P τ L : Set _)) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (torusCutLostVertices T τ L (rgTorusPatternSupport P)).card)
```

* Torus, cut, and finite pattern: `T`, `a`, `b`, and `P` specify the finite planar lifts.
* Boundary strip: `τ`, `L`, and `hL` determine the edge filter and the lost support vertices.
* Area: `diagonalArea` of the near-boundary lozenge union is bounded by the per-tile area `2` and the fixed Jacobian.
* Source mapping: the boundary-lozenge loss after `#boundary-cut`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusCutOpenCrossingEdges_area_le_lostBlackVertices`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenCrossingEdges_area_le_lostBlackVertices
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card)
```

* Torus and translated cut-open pattern: `T`, `a`, `b`, and `P` specify the lifted edges.
* Boundary phase: `τ` and `hphase` identify the selected cut.
* Crossing region: `coveredRegion` unions the crossing lozenges.
* Conclusion: its area is bounded by the lozenge area factor times twice the number of lost support vertices.
* Source mapping: the cut-boundary lozenge area loss, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusCutOpenPlanarEdges_card_le_volume`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarEdges_card_le_volume
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    ENNReal.ofReal (1 / 16) * (rgTorusCutOpenPlanarEdges T a b P).card ≤
      volume (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _))
```

* Torus and translated fundamental cell: `T`, `a`, and `b` select the cut-open chart.
* Torus pattern: `P` supplies its finite family of labelled edge-orbit lifts.
* Conclusion: distinct lifted edges have distinct black anchors, so their fixed-area insets give a lower bound for the finite covered region.
* Source mapping: area/count conversion for the finite lifted matching, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusCutOpenCrossingEdges_area_le_fraction`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenCrossingEdges_area_le_fraction
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcut : ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
      δ * (rgTorusPatternSupport P).card) :
    diagonalArea (coveredRegion
        (rgTorusCutOpenCrossingEdges T a b P : Set _)) ≤
      ENNReal.ofReal (64 * δ) * diagonalArea
        (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _))
```

* Torus and selected cut: `T`, `a`, `b`, `τ`, and `hphase` specify the chart and its boundary.
* Pattern: `P` supplies the quotient matching and its finite lifted matching.
* Lost support count: `δ`, `hδ`, and `hcut` bound the number of support vertices near the cut by a fraction of the full support.
* Conclusion: disjoint black insets lower-bound the total region area, so the crossing-lozenge area is at most `64δ` times that area.
* Source mapping: the cut-boundary loss conversion in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/
