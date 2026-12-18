-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationExterior
public import TiltedIsing.Impl.RG.TorusFatTransformationCoverage
public import TiltedIsing.Impl.RG.TorusFatTransformationKernel
public import TiltedIsing.Impl.RG.PropFermionInputPlanar
public import TiltedIsing.Impl.RG.TorusFatTransformationCutLift
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
public import TiltedIsing.Impl.RG.TorusFatTransformationFatness
public import TiltedIsing.Impl.RG.TorusFatTransformationBallMatching
public import TiltedIsing.Impl.RG.TorusFatTransformationBoundaryEdges
public import TiltedIsing.Impl.Lozenge.GeometryTorusBoundaryCut
public import TiltedIsing.Impl.Lozenge.GeometryInteriorCoverage
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Cut and chart data for torus entropy patches

Source Lemma 5.14 [`lem:torus-entropy-patches`]. This module retains
only the source-route cut and local-chart carriers. The proof route is the
translated boundary cut, a single cut-open planar lift, `fatCoverage` on that
lift, and transfer of the actual canonical-completion kernel to each retained
square. Finite greedy enlargement and quotient-area counting are not used.

The local first-integration kernel gauge identity, the planar coverage
specialization, a cut-open planar fatness transfer, a finite cut-open planar
matching, its quotient-region projection identity, and the deep-ball-core
containment are proved carriers. The common-cut area/count bridge now gives
the finite cut-open matching the planar fatness needed by `fatCoverage`.
-/

public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge MeasureTheory

/-- On a finite local chart, the actual torus Berezin kernel entry is the
planar sum of its orientation-labelled edge coefficients (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
Injectivity is required only on the row set together with its one-step
neighbor shell, so finite patch windows are admissible. -/
theorem rgBerezinTorusKernel_cutOpen_chart_entry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgBerezinTorusKernel w y
      ((rgBerezinCoordinateIndex T).symm
        (QuotientAddGroup.mk' (rgPeriodLattice T.basis) p))
      ((rgBerezinCoordinateIndex T).symm
        (QuotientAddGroup.mk' (rgPeriodLattice T.basis) q)) =
      ∑ r : Fin 3,
        if q = honeycombNeighborCoord p r then
          rgPlanarBerezinEdgeCoefficient w y
            (blackVertex p, whiteVertex q) else 0 := by
  classical
  let L := rgPeriodLattice T.basis
  let idx : HexCoord → Fin (Fintype.card (HexCoord ⧸ L)) := fun x =>
    (rgBerezinCoordinateIndex T).symm (QuotientAddGroup.mk' L x)
  have hrow (p : HexCoord) :
      (rgBerezinCoordinateIndex T) (idx p) = QuotientAddGroup.mk' L p := by
    simp [idx]
  have hwhite (r : Fin 3) :
      rgTorusEdgeWhiteEndpoint (rgBerezinEdgeAt (idx p) r) =
        quotientHex L (whiteVertex (honeycombNeighborCoord p r)) := by
    change quotientNeighbor L ((rgBerezinCoordinateIndex T (idx p), true)) r = _
    rw [hrow]
    have hblack : quotientHex L (blackVertex p) =
        (QuotientAddGroup.mk' L p, true) := rfl
    rw [← hblack]
    exact quotientNeighbor_mk L (blackVertex p) r
  have hwhiteCoord (r : Fin 3) :
      (rgTorusEdgeWhiteEndpoint (rgBerezinEdgeAt (idx p) r)).1 =
        QuotientAddGroup.mk' L (honeycombNeighborCoord p r) := by
    have h := congrArg Prod.fst (hwhite r)
    simpa [quotientHex, whiteVertex] using h
  have hcondition (r : Fin 3) :
      (rgBerezinOrbitPair (rgBerezinEdgeAt (idx p) r)).2 = idx q ↔
        q = honeycombNeighborCoord p r := by
    change (rgBerezinCoordinateIndex T).symm
        (rgTorusEdgeWhiteEndpoint (rgBerezinEdgeAt (idx p) r)).1 =
      (rgBerezinCoordinateIndex T).symm (QuotientAddGroup.mk' L q) ↔ _
    constructor
    · intro h
      have hquot := (rgBerezinCoordinateIndex T).symm.injective h
      rw [hwhiteCoord r] at hquot
      have hq' : q ∈ (V : Set HexCoord) ∪ (V.biUnion
          (fun x => Finset.univ.image (fun d : Fin 3 => honeycombNeighborCoord x d)) :
          Set HexCoord) :=
        Set.mem_union_left _ (Finset.mem_coe.mpr hq)
      have hr' : honeycombNeighborCoord p r ∈ (V : Set HexCoord) ∪ (V.biUnion
          (fun x => Finset.univ.image (fun d : Fin 3 => honeycombNeighborCoord x d)) :
          Set HexCoord) :=
        Set.mem_union_right _ (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨p, hp,
            Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩))
      exact hchart hq' hr' hquot.symm
    · intro h
      subst q
      change (rgBerezinCoordinateIndex T).symm
          (rgTorusEdgeWhiteEndpoint (rgBerezinEdgeAt (idx p) r)).1 =
        (rgBerezinCoordinateIndex T).symm
          (QuotientAddGroup.mk' L (honeycombNeighborCoord p r))
      rw [hwhiteCoord r]
  rw [rgBerezinTorusKernel_apply_eq_directions]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hqr : q = honeycombNeighborCoord p r
  · rw [if_pos ((hcondition r).2 hqr), if_pos hqr]
    subst q
    simp [rgBerezinEdgeCoefficient, rgBerezinEdgeAt,
      rgBerezinLiquidEdgeWeight, rgPlanarBerezinEdgeCoefficient,
      edgeOrientation_blackNeighbor]
  · rw [if_neg (mt (hcondition r).1 hqr), if_neg hqr]

/-- Apply the proved planar fat-coverage theorem to a finite pattern lifted
from a torus cut (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). The conclusion retains the source grid
squares and their placed patch interiors; the preceding cut-lift argument
must supply `hfat` for this planar pattern. -/
theorem torusEntropyPatches_cover_liftedPattern
    (η : ℝ) (hη : 0 < η) (L : ℕ+) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (Q : Finset (HexVertex × HexVertex)),
      (∀ e ∈ Q, honeycomb.Adj e.1 e.2) →
      ∀ ε R : {x : ℝ // 0 < x}, ε.val ≤ ε₀ → R₀ ≤ R.val →
      IsFat (coveredRegion (Q : Set (HexVertex × HexVertex))) ε R →
      ∃ P : Finset HexCoord,
        (∀ p ∈ P, cellTriangles L p ⊆ triangleSupport Q) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
        (((triangleSupport Q \ P.biUnion (cellTriangles L)).card : ℝ) ≤
          η * (triangleSupport Q).card) ∧
        (∀ T : PlaneHoneycombMatching,
          (((triangleSupport Q \
              P.biUnion (coveragePlacedInterior L T)).card : ℝ) ≤
              8 * (η + (L : ℝ)⁻¹) * (triangleSupport Q).card) ∧
          (∀ p ∈ P, ∀ v ∈ coveragePlacedInterior L T p,
            v ∈ coveragePlacedPatch L T p ∧
              ∀ w, honeycomb.Adj v w → w ∈ coveragePlacedPatch L T p)) := by
  exact fatCoverage η hη L

/-- The deep ball core of the cut lift is covered by the finite matching of
edge-orbit representatives. The ten-unit safety margin comes from the
lozenge diameter estimate (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_liftedBallUnion_subset_cutOpenPattern
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (P : RGTorusPattern T) (R : {x : ℝ // 0 < x})
    (centers : Set DiagonalPoint)
    (hcenters : ∀ q ∈ centers,
      q ∈ rgTorusOpenCutCell T a b ∧
        q ∉ torusCutBoundaryLayer T.basis τ (R.1 + 10))
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (hcovered : ∀ q ∈ centers, ∀ x ∈ triangularBall q R.1,
      rgTorusProjection T x ∈ rgTorusCoveredRegion T P) :
    triangularBallUnion centers R.1 ⊆
      coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _) := by
  intro x hx
  rcases hx with ⟨q, hq, hxball⟩
  exact rgTorusCutOpenPlanar_ballCore_subset T H hH hshape τ a b hphase P R q
    (hcenters q hq).1 (hcenters q hq).2 hsmall x hxball (hcovered q hq x hxball)

/-- The part of the finite cut-open matching outside the half-open lift is
contained in the lozenges crossing the open cut. This isolates the only
finite-region excess charged in the area transfer (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_cutOpenPattern_outside_lift_subset_crossings
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (x : DiagonalPoint)
    (hx : x ∈ coveredRegion
      (rgTorusCutOpenPlanarEdges T a b P : Set (HexVertex × HexVertex)))
    (hout : x ∉ rgTorusHalfOpenLiftRegion T a b
      (rgTorusCoveredRegion T P)) :
    x ∈ coveredRegion
      (rgTorusCutOpenCrossingEdges T a b P : Set (HexVertex × HexVertex)) := by
  classical
  have hproj : rgTorusProjection T x ∈ rgTorusCoveredRegion T P := by
    have himage : rgTorusProjection T x ∈ rgTorusProjection T ''
        coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _) :=
      ⟨x, hx, rfl⟩
    rw [rgTorusCutOpenPlanarRegion_projection] at himage
    exact himage
  have hxcell : x ∉ rgTorusHalfOpenCutCell T a b := by
    intro hcell
    exact hout ⟨hcell, hproj⟩
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
  have hcross : ¬ lozengeRegion e ⊆ rgTorusOpenCutCell T a b := by
    intro hcontained
    have hopen : x ∈ rgTorusOpenCutCell T a b := hcontained hxe
    have hhalf : x ∈ rgTorusHalfOpenCutCell T a b := by
      rcases hopen with ⟨ha, ha', hb, hb'⟩
      exact ⟨⟨ha.le, ha'⟩, ⟨hb.le, hb'⟩⟩
    exact hxcell hhalf
  exact Set.mem_iUnion₂.mpr ⟨e,
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp he, hcross⟩), hxe⟩

/-- Transfer an explicit lifted ball core to a finite cut-open matching.
The only extra exceptional area is the part of the finite region outside the
lift, charged to `X` (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_finiteRegion_isFat_of_remainder
    (U Q Core E X : Set DiagonalPoint)
    (ε θ R : {x : ℝ // 0 < x})
    (hballCore : ∃ centers : Set DiagonalPoint,
      Core = triangularBallUnion centers R.1)
    (hE : diagonalArea E ≤ ENNReal.ofReal ε.1 * diagonalArea U)
    (hCoreQ : Core ⊆ Q)
    (hQremainder : Q \ Core ⊆ E ∪ X)
    (hUarea : diagonalArea U ≤ diagonalArea Q)
    (hX : diagonalArea X ≤ ENNReal.ofReal θ.1 * diagonalArea Q) :
    IsFat Q ⟨ε.1 + θ.1, add_pos ε.2 θ.2⟩ R := by
  obtain ⟨centers, hcenters⟩ := hballCore
  have hQdecomp : Q = Core ∪ (Q \ Core) := by
    ext x
    constructor
    · intro hx
      by_cases hc : x ∈ Core
      · exact Or.inl hc
      · exact Or.inr ⟨hx, hc⟩
    · intro hx
      rcases hx with hc | ⟨hq, _⟩
      · exact hCoreQ hc
      · exact hq
  have hbad : diagonalArea (Q \ Core) ≤
      ENNReal.ofReal (ε.1 + θ.1) * diagonalArea Q := by
    unfold diagonalArea
    calc
      ENNReal.ofReal (1 / Real.sqrt 3) * volume (Q \ Core) ≤
          ENNReal.ofReal (1 / Real.sqrt 3) * volume (E ∪ X) :=
            mul_le_mul' le_rfl (measure_mono hQremainder)
      _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) * (volume E + volume X) :=
            mul_le_mul' le_rfl (measure_union_le E X)
      _ = diagonalArea E + diagonalArea X := by
            unfold diagonalArea
            ring
      _ ≤ ENNReal.ofReal ε.1 * diagonalArea U +
          ENNReal.ofReal θ.1 * diagonalArea Q := add_le_add hE hX
      _ ≤ ENNReal.ofReal ε.1 * diagonalArea Q +
          ENNReal.ofReal θ.1 * diagonalArea Q :=
            add_le_add (mul_le_mul' le_rfl hUarea) le_rfl
      _ = ENNReal.ofReal (ε.1 + θ.1) * diagonalArea Q := by
            rw [ENNReal.ofReal_add ε.2.le θ.2.le]
            ring
  exact ⟨Core, Q \ Core, hQdecomp, ⟨centers, hcenters⟩, hbad⟩

/-- Transfer torus fatness to the finite cut-open edge-orbit matching.
The cut strip controls the lifted exceptional part, while the lost-support
count controls the finite lozenges outside the lift. The ball core stays in
the finite region by the small-ball chart (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_cutOpenFinitePattern_isFat
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (P : RGTorusPattern T) (ε R δ κ : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (hcutArea : rgTorusArea T
      (rgTorusCoveredRegion T P ∩
        rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) ≤
      ENNReal.ofReal δ.1 * rgTorusArea T (rgTorusCoveredRegion T P))
    (hcutCount : ((torusCutLostVertices T τ 10
      (rgTorusPatternSupport P)).card : ℝ) ≤
        κ.1 * (rgTorusPatternSupport P).card) :
    IsFat (coveredRegion
      (rgTorusCutOpenPlanarEdges T a b P : Set (HexVertex × HexVertex)))
      ⟨ε.1 + δ.1 + 64 * κ.1,
        add_pos (add_pos ε.2 δ.2) (mul_pos (by norm_num) κ.2)⟩ R := by
  classical
  let W := rgTorusCoveredRegion T P
  let U := rgTorusHalfOpenLiftRegion T a b W
  let Q := coveredRegion
    (rgTorusCutOpenPlanarEdges T a b P : Set (HexVertex × HexVertex))
  let X := coveredRegion
    (rgTorusCutOpenCrossingEdges T a b P : Set (HexVertex × HexVertex))
  obtain ⟨Wf, Wboundary, hW, ⟨centers, hWf⟩, hboundaryArea⟩ := hfat
  let liftCenters := rgTorusCutLiftCenters T a b τ centers R.1
  have hballs : ∀ c ∈ centers, rgTorusBall T c R.1 ⊆ W := by
    intro c hc z hz
    change z ∈ rgTorusCoveredRegion T P
    rw [hW]
    left
    rw [hWf]
    exact Set.mem_iUnion₂.mpr ⟨c, hc, hz⟩
  have hcoreSubsetU : triangularBallUnion liftCenters R.1 ⊆ U := by
    exact rgTorusCutLift_ballUnion_subset_halfOpenLift T a b τ hphase W
      centers R hballs
  have hcovered : ∀ q ∈ liftCenters, ∀ x ∈ triangularBall q R.1,
      rgTorusProjection T x ∈ W := by
    intro q hq x hx
    have hq' : q ∈ rgTorusCutLiftCenters T a b τ centers R.1 := by
      simpa [liftCenters] using hq
    have hc : rgTorusProjection T q ∈ centers := hq'.2.1
    have hqball : rgTorusProjection T x ∈ rgTorusBall T
        (rgTorusProjection T q) R.1 := by
      rw [rgTorusBall_eq_projection_image_of_lift T
        (rgTorusProjection T q) q R.1 R.2 rfl]
      exact ⟨x, hx, rfl⟩
    exact (hballs (rgTorusProjection T q) hc) hqball
  have hcoreQ : triangularBallUnion liftCenters R.1 ⊆ Q := by
    exact torusEntropyPatches_liftedBallUnion_subset_cutOpenPattern T H hH
      hshape τ a b hphase P R liftCenters (by
        intro q hq
        have hq' : q ∈ rgTorusCutLiftCenters T a b τ centers R.1 := by
          simpa [liftCenters] using hq
        exact ⟨hq'.1, hq'.2.2⟩) hsmall hcovered
  have hUmeas : MeasurableSet U := by
    exact rgTorusHalfOpenLiftRegion_pattern_measurable T a b P
  have hUarea : diagonalArea U = rgTorusArea T W := by
    exact rgTorusHalfOpenLiftRegion_area_eq T a b W hUmeas
  have hremMeas : MeasurableSet (U \ triangularBallUnion liftCenters R.1) :=
    hUmeas.diff (isOpen_triangularBallUnion liftCenters R.1 R.2).measurableSet
  have hremInj : Set.InjOn (rgTorusProjection T)
      (U \ triangularBallUnion liftCenters R.1) := by
    intro x hx y hy hxy
    exact rgTorusHalfOpenLiftRegion_injOn T a b W hx.1 hy.1 hxy
  have hremImage : rgTorusProjection T ''
      (U \ triangularBallUnion liftCenters R.1) ⊆
      Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) := by
    exact rgTorusCutLift_remainder_image_subset T a b τ hphase W Wf Wboundary
      centers R hW hWf U (by
        intro x hx
        simpa [U, rgTorusHalfOpenLiftRegion] using hx)
  have hE : diagonalArea (U \ triangularBallUnion liftCenters R.1) ≤
      ENNReal.ofReal (ε.1 + δ.1) * diagonalArea U := by
    rw [← rgTorusArea_projection_eq T _ hremMeas hremInj]
    calc
      rgTorusArea T (rgTorusProjection T ''
          (U \ triangularBallUnion liftCenters R.1)) ≤
          rgTorusArea T
            (Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T τ
              (2 * R.1 + 10))) := rgTorusArea_mono T hremImage
      _ ≤ rgTorusArea T Wboundary + rgTorusArea T
          (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) :=
            rgTorusArea_union_le T _ _
      _ ≤ ENNReal.ofReal ε.1 * rgTorusArea T W +
          ENNReal.ofReal δ.1 * rgTorusArea T W :=
            add_le_add hboundaryArea hcutArea
      _ = ENNReal.ofReal (ε.1 + δ.1) * diagonalArea U := by
            rw [ENNReal.ofReal_add ε.2.le δ.2.le, ← hUarea]
            ring
  have hUQ : diagonalArea U ≤ diagonalArea Q := by
    rw [hUarea]
    exact rgTorusCutOpenPlanarRegion_area_le T a b P
  have hX : diagonalArea X ≤ ENNReal.ofReal (64 * κ.1) * diagonalArea Q := by
    exact rgTorusCutOpenCrossingEdges_area_le_fraction T a b P τ hphase
      κ.1 κ.2.le hcutCount
  have hQremainder : Q \ triangularBallUnion liftCenters R.1 ⊆
      (U \ triangularBallUnion liftCenters R.1) ∪ X := by
    intro x hx
    by_cases hxu : x ∈ U
    · have hcoreOrE : x ∈ triangularBallUnion liftCenters R.1 ∨
          x ∈ U \ triangularBallUnion liftCenters R.1 := by
        by_cases hc : x ∈ triangularBallUnion liftCenters R.1
        · exact Or.inl hc
        · exact Or.inr ⟨hxu, hc⟩
      rcases hcoreOrE with hc | he
      · exact (hx.2 hc).elim
      · exact Or.inl he
    · exact Or.inr
        (torusEntropyPatches_cutOpenPattern_outside_lift_subset_crossings
          T a b P x hx.1 hxu)
  have hθ : (0 : ℝ) < 64 * κ.1 := mul_pos (by norm_num) κ.2
  have hfatQ := torusEntropyPatches_finiteRegion_isFat_of_remainder
    U Q (triangularBallUnion liftCenters R.1)
    (U \ triangularBallUnion liftCenters R.1) X
    ⟨ε.1 + δ.1, add_pos ε.2 δ.2⟩ ⟨64 * κ.1, hθ⟩ R
    ⟨liftCenters, rfl⟩ hE hcoreQ hQremainder hUQ hX
  simpa [Q, U, X, add_assoc] using hfatQ

/-!
## Statement — `torusEntropyPatches_finiteRegion_isFat_of_remainder`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_finiteRegion_isFat_of_remainder
    (U Q Core E X : Set DiagonalPoint)
    (ε θ R : {x : ℝ // 0 < x})
    (hballCore : ∃ centers : Set DiagonalPoint,
      Core = triangularBallUnion centers R.1)
    (hE : diagonalArea E ≤ ENNReal.ofReal ε.1 * diagonalArea U)
    (hCoreQ : Core ⊆ Q)
    (hQremainder : Q \\ Core ⊆ E ∪ X)
    (hUarea : diagonalArea U ≤ diagonalArea Q)
    (hX : diagonalArea X ≤ ENNReal.ofReal θ.1 * diagonalArea Q) :
    IsFat Q ⟨ε.1 + θ.1, add_pos ε.2 θ.2⟩ R
```

* Lifted region and finite region: `U` and `Q` are the two measured carriers.
* Core and error sets: `Core`, `E`, and `X` give the ball core, the lifted exceptional part, and the finite-region excess.
* Ball core: `hballCore` identifies `Core` with a union of radius-`R` balls.
* Area and containment clauses: `hE`, `hCoreQ`, `hQremainder`, `hUarea`, and `hX` account for all exceptional area.
* Conclusion: `Q` is `(ε+θ,R)`-fat.
* Source mapping: finite matching fatness transfer in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_liftedBallUnion_subset_cutOpenPattern`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_liftedBallUnion_subset_cutOpenPattern
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (P : RGTorusPattern T) (R : {x : ℝ // 0 < x})
    (centers : Set DiagonalPoint)
    (hcenters : ∀ q ∈ centers,
      q ∈ rgTorusOpenCutCell T a b ∧
        q ∉ torusCutBoundaryLayer T.basis τ (R.1 + 10))
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (hcovered : ∀ q ∈ centers, ∀ x ∈ triangularBall q R.1,
      rgTorusProjection T x ∈ rgTorusCoveredRegion T P) :
    triangularBallUnion centers R.1 ⊆
      coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)
```

* Torus shape and local scale: `T`, `H`, `hH`, `hshape`, and `hsmall` provide the bounded-chart regime.
* Cut and phase: `τ`, `a`, `b`, and `hphase` specify one translated open cell.
* Pattern and ball centers: `P`, `R`, and `centers` give the lifted ball core.
* Deep-center and covered-ball clauses: `hcenters` and `hcovered` keep every core ball away from the cut and inside the quotient pattern region.
* Conclusion: every deep core point is contained in the finite cut-open planar matching region.
* Source mapping: retained periodic ball cores in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_cutOpenPattern_outside_lift_subset_crossings`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenPattern_outside_lift_subset_crossings
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    (x : DiagonalPoint)
    (hx : x ∈ coveredRegion
      (rgTorusCutOpenPlanarEdges T a b P : Set (HexVertex × HexVertex)))
    (hout : x ∉ rgTorusHalfOpenLiftRegion T a b
      (rgTorusCoveredRegion T P)) :
    x ∈ coveredRegion
      (rgTorusCutOpenCrossingEdges T a b P : Set (HexVertex × HexVertex))
```

* Torus, cut and pattern: `T`, `a`, `b`, and `P` specify the canonical finite lift and half-open chart.
* Finite-region point: `x` and `hx` put the point in a lifted pattern lozenge.
* Outside-lift clause: `hout` says the point does not lie in the half-open lift of the quotient covered region.
* Conclusion: its finite lifted lozenge must cross the open cut and belongs to the crossing family.
* Source mapping: the cut-boundary contribution in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_cutOpenFinitePattern_isFat`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenFinitePattern_isFat
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H)
    (P : RGTorusPattern T) (ε R δ κ : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (τ : TorusCutPhase) (a b : ℝ)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H))
    (hcutArea : rgTorusArea T
      (rgTorusCoveredRegion T P ∩
        rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) ≤
      ENNReal.ofReal δ.1 * rgTorusArea T (rgTorusCoveredRegion T P))
    (hcutCount : ((torusCutLostVertices T τ 10
      (rgTorusPatternSupport P)).card : ℝ) ≤
        κ.1 * (rgTorusPatternSupport P).card) :
    IsFat (coveredRegion
      (rgTorusCutOpenPlanarEdges T a b P : Set (HexVertex × HexVertex)))
      ⟨ε.1 + δ.1 + 64 * κ.1,
        add_pos (add_pos ε.2 δ.2) (mul_pos (by norm_num) κ.2)⟩ R
```

* Torus and bounded-shape regime: `T`, `H`, `hH`, and `hshape`.
* Pattern fatness and radius: `P`, `ε`, `R`, and `hfat`.
* Common cut phase and real cell: `τ`, `a`, `b`, and `hphase`.
* Locality: `hsmall` makes the radius `R+10` core chart injective.
* Area loss at the cut: `δ` and `hcutArea` bound the lifted fat-region strip.
* Lost support count: `κ` and `hcutCount` bound the same cut's lost vertices.
* Conclusion: the finite edge-orbit lift is fat with both cut losses included.
* Source mapping: cut-open lift, finite matching and crossing-lozenge estimates in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-- Cut-open planar fatness for an admissible torus pattern. The area
averaging strip has width `2R + L`, leaving room for the separate boundary
cut of support vertices used to place the retained side-`L` squares. The
bound is uniform through the family shape constant (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_cutOpenLift_fat_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ τ : TorusCutPhase,
      IsFat (rgTorusHalfOpenLiftRegion T
        (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2
        (rgTorusCoveredRegion T P))
        ⟨ε.1 + 12 * F.shapeConstant * (2 * R.1 + L + 10) /
          (T.scale : ℝ), by
            have hwide : 0 < 2 * R.1 + L + 10 := by linarith [R.2]
            have hscale : (0 : ℝ) < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
            apply add_pos ε.2
            apply div_pos
            · exact mul_pos (mul_pos (by norm_num) F.shapeConstant_pos) hwide
            · exact hscale⟩ R := by
  have hwide : 2 * R.1 + 10 ≤ 2 * R.1 + L + 10 := by linarith
  exact rgTorusFat_cutOpenLift_isFat_of_areaAverage T F.shapeConstant
    F.shapeConstant_pos (F.bounded_shape T hT) P ε R hfat
    (2 * R.1 + L + 10) (by linarith [R.2]) hwide

/-- The source boundary-cut estimate, uniformly specialized to every
torus in a general admissible coefficient family. Its constant depends only
on the bounded-shape constant already in `RGAdmissible` (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/
theorem torusEntropyPatches_boundaryCut_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ T : RGTorusShape, T ∈ F.tori →
      ∀ L : ℝ, 0 ≤ L →
        (∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
          torusCutMeasure
            {τ | torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L} ≤
              ENNReal.ofReal (C * L / (T.scale : ℝ))) ∧
        (∀ S : Finset (QuotientHexVertex (rgPeriodLattice T.basis)),
          ∃ τ : TorusCutPhase,
            ((torusCutLostVertices T τ L S).card : ℝ) ≤
              C * L / (T.scale : ℝ) * S.card) := by
  obtain ⟨C, hC, hcut⟩ :=
    torusEntropyPatches_boundaryCut F.shapeConstant F.shapeConstant_pos
  refine ⟨C, hC, ?_⟩
  intro T hT L hL
  exact hcut T (F.bounded_shape T hT) L hL

/-- The selected boundary cut's vertex loss gives the corresponding
fixed-cell quotient-area loss, uniformly for every admissible torus family
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_boundaryCut_area_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (L : ℝ) (hL : 0 ≤ L)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L S).card : ℝ) ≤
        C * L / (T.scale : ℝ) * S.card ∧
      rgTorusArea T (rgTorusVertexInsetUnion T
        (torusCutLostVertices T τ L S)) ≤
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) *
          ENNReal.ofReal (C * L / (T.scale : ℝ) * S.card) := by
  obtain ⟨C, hC, hcut⟩ := torusEntropyPatches_boundaryCut_of_admissible F
  obtain ⟨τ, hcount⟩ := (hcut T hT L hL).2 S
  refine ⟨C, hC, τ, hcount, ?_⟩
  apply rgTorusArea_vertexInsetUnion_le_of_card
  · positivity
  · exact hcount

/-- The boundary cut's lost support vertices own a quotient region whose
area is bounded by the fixed triangle-cell area times the cut's vertex
count. This is the upper area-to-count conversion needed for the cut loss
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_boundaryCut_triangleArea_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (L : ℝ) (hL : 0 ≤ L)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L S).card : ℝ) ≤
        C * L / (T.scale : ℝ) * S.card ∧
      rgTorusArea T
        (⋃ v ∈ ((torusCutLostVertices T τ L S) : Set _), rgTorusTriangleCell T v) ≤
        ENNReal.ofReal (1 / Real.sqrt 3) *
          ENNReal.ofReal (C * L / (T.scale : ℝ) * S.card) := by
  obtain ⟨C, hC, τ, hcount, _hInsetArea⟩ :=
    torusEntropyPatches_boundaryCut_area_of_admissible F T hT L hL S
  refine ⟨C, hC, τ, hcount, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        ENNReal.ofReal ((torusCutLostVertices T τ L S).card : ℝ) := by
          rw [ENNReal.ofReal_natCast]
          exact rgTorusArea_triangleCellUnion_le T _
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        ENNReal.ofReal (C * L / (T.scale : ℝ) * S.card) := by
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hcount)

/-- Uniform source-route data for a fat support in any torus of a general
`RGAdmissible` family: its quotient fat decomposition, embedded half-radius
ball charts, and the translated cut loss (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). This is input to
the later cut-open lift and planar `fatCoverage` argument; it does not claim
a finite family of retained squares.
-/
theorem torusEntropyPatches_localData_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hsmall : R.1 < (T.scale : ℝ) / (3 * F.shapeConstant))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          Wf = rgTorusBallUnion T centers R.1 ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          (∀ c ∈ centers, ∃ q : DiagonalPoint,
              rgTorusProjection T q = c ∧
              Set.InjOn (rgTorusProjection T)
                {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2} ∧
              rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card := by
  exact rgIsFatTorusPattern_embeddedPatchCutData T P ε R F.shapeConstant
    F.shapeConstant_pos (F.bounded_shape T hT) hsmall hfat L hL

/-- The boundary-cut support estimate and the cut-open chart together lift
each retained quotient support vertex into the selected open cell for every
general admissible family. This is the discrete cut-open support carrier
used before applying local planar coverage (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_retainedSupportVertices_lift_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hsmall : R.1 < (T.scale : ℝ) / (3 * F.shapeConstant))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
        C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card ∧
      ∀ v ∈ rgTorusPatternSupport P,
        v ∉ torusCutLostVertices T τ L (rgTorusPatternSupport P) →
        ∃ x : DiagonalPoint,
          x ∈ rgTorusOpenCutCell T
            (rgTorusCutPhaseRealRepresentatives τ).1
            (rgTorusCutPhaseRealRepresentatives τ).2 ∧
          rgTorusProjection T x =
            rgTorusProjection T (torusCutVertexLift T v) := by
  classical
  obtain ⟨C, hC, τ, Wf, Wboundary, centers, hdecomp, hballs, harea,
      hcharts, hcut⟩ := torusEntropyPatches_localData_of_admissible
        F T hT P ε R hsmall hfat L hL
  refine ⟨C, hC, τ, hcut, ?_⟩
  intro v hv hnotlost
  have hvaway : torusCutVertexLift T v ∉ torusCutBoundaryLayer T.basis τ L := by
    intro hnear
    apply hnotlost
    unfold torusCutLostVertices
    exact Finset.mem_filter.mpr ⟨hv, hnear⟩
  exact rgTorusCutOpenLift_supportVertex_exists T τ L hL v hvaway

/-- Equal quotient triangles have equal projected closed regions for the
general RG period lattice (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusProjection_triangleRegion_eq_of_quotientHex_eq
    (T : RGTorusShape) {u v : HexVertex}
    (huv : quotientHex (rgPeriodLattice T.basis) u =
      quotientHex (rgPeriodLattice T.basis) v) :
    rgTorusProjection T '' triangleRegion u =
      rgTorusProjection T '' triangleRegion v := by
  obtain ⟨ht, hcolor⟩ := (quotientHex_eq_iff _ _ _).mp huv
  let t := u.1 - v.1
  have hu : u = translateHex t v := by
    apply Prod.ext
    · change u.1 = v.1 + (u.1 - v.1)
      abel
    · exact hcolor
  have hperiod (x : DiagonalPoint) :
      rgTorusProjection T (x + realHex t) = rgTorusProjection T x := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change x + realHex t - x ∈ (rgPeriodLattice T.basis).map realHexHom
    rw [show x + realHex t - x = realHex t by abel]
    exact AddSubgroup.mem_map.mpr ⟨t, ht, rfl⟩
  rw [hu]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let y := x - realHex t
    have hxy : y + realHex t = x := by dsimp [y]; abel
    have hy : y ∈ triangleRegion v := by
      apply (mem_triangleRegion_translate t v y).mp
      simpa [hxy] using hx
    exact ⟨y, hy, by
      calc
        rgTorusProjection T y = rgTorusProjection T (y + realHex t) := (hperiod y).symm
        _ = rgTorusProjection T x := congrArg (rgTorusProjection T) hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + realHex t, (mem_triangleRegion_translate t v x).mpr hx,
      hperiod x⟩

/-- The fixed-area quotient insets of a torus pattern's support lie in its
covered region, including both endpoint colors and winding edges
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusVertexInsetUnion_subset_coveredRegion
    (T : RGTorusShape) (P : RGTorusPattern T) :
    rgTorusVertexInsetUnion T (rgTorusPatternSupport P) ⊆
      rgTorusCoveredRegion T P := by
  classical
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hxInset⟩ := Set.mem_iUnion₂.mp hx
  have hsupport : v ∈ rgTorusPatternSupport P := hv
  unfold rgTorusPatternSupport rgTorusEdgeFamilySupport at hsupport
  obtain ⟨e, he, hendpoint⟩ := Finset.mem_biUnion.mp hsupport
  have hendpoint' : v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
    simpa [rgTorusEdgeOrbitSupport] using hendpoint
  let lift := rgTorusCutOpenEdgeLift T 0 0 e
  have hlift := rgTorusCutOpenEdgeLift_spec T 0 0 e
  let rep := quotientHexRepresentative (rgPeriodLattice T.basis) v
  have hrep : quotientHex (rgPeriodLattice T.basis) rep = v :=
    quotientHexRepresentative_spec _ _
  have hxRep : x ∈ triangleRegion rep := coverageInset_subset rep hxInset
  have hliftColor : lift.1.2 = true := by
    have h := congrArg Prod.snd hlift.2.1
    have hcolor : lift.1.2 = e.1.1.2 := by
      simpa [quotientHex] using h
    exact hcolor.trans e.1.property
  have hliftBlack : blackVertex lift.1.1 = lift.1 := by
    apply Prod.ext
    · rfl
    · simp [blackVertex, hliftColor]
  rcases hendpoint' with hblack | hwhite
  · have hRepLift : quotientHex (rgPeriodLattice T.basis) rep =
        quotientHex (rgPeriodLattice T.basis) lift.1 := by
      calc
        _ = v := hrep
        _ = e.1.1 := hblack
        _ = _ := hlift.2.1.symm
    have htri := rgTorusProjection_triangleRegion_eq_of_quotientHex_eq T hRepLift
    have hxLift : rgTorusProjection T x ∈
        rgTorusProjection T '' triangleRegion lift.1 := by
      rw [← htri]
      exact ⟨x, hxRep, rfl⟩
    rcases hxLift with ⟨y, hy, hproj⟩
    refine ⟨e, he, lift.1.1, ?_, ⟨y, ?_, hproj⟩⟩
    · change quotientHex (rgPeriodLattice T.basis) (blackVertex lift.1.1) = e.1.1
      rw [hliftBlack]
      exact hlift.2.1
    · rw [lozengeRegion, hliftBlack]
      change y ∈ triangleRegion lift.1 ∪ triangleRegion lift.2
      exact Or.inl hy
  · have hRepLift : quotientHex (rgPeriodLattice T.basis) rep =
        quotientHex (rgPeriodLattice T.basis) lift.2 := by
      calc
        _ = v := hrep
        _ = rgTorusEdgeWhiteEndpoint e := hwhite
        _ = _ := hlift.2.2.symm
    have htri := rgTorusProjection_triangleRegion_eq_of_quotientHex_eq T hRepLift
    have hxLift : rgTorusProjection T x ∈
        rgTorusProjection T '' triangleRegion lift.2 := by
      rw [← htri]
      exact ⟨x, hxRep, rfl⟩
    rcases hxLift with ⟨y, hy, hproj⟩
    refine ⟨e, he, lift.1.1, ?_, ⟨y, ?_, hproj⟩⟩
    · change quotientHex (rgPeriodLattice T.basis) (blackVertex lift.1.1) = e.1.1
      rw [hliftBlack]
      exact hlift.2.1
    · rw [lozengeRegion, hliftBlack]
      change y ∈ triangleRegion lift.1 ∪ triangleRegion lift.2
      exact Or.inr hy

/-- The quotient area of a torus pattern is bounded by a fixed constant
times its support count (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCoveredRegion_area_le_support
    (T : RGTorusShape) (P : RGTorusPattern T) :
    rgTorusArea T (rgTorusCoveredRegion T P) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (rgTorusPatternSupport P).card := by
  calc
    _ ≤ diagonalArea (coveredRegion
        (rgTorusCutOpenPlanarEdges T 0 0 P : Set _)) :=
      rgTorusCutOpenPlanarRegion_area_le T 0 0 P
    _ = ENNReal.ofReal (1 / Real.sqrt 3) *
        volume (coveredRegion
          (rgTorusCutOpenPlanarEdges T 0 0 P : Set _)) := rfl
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        (2 * (rgTorusCutOpenPlanarEdges T 0 0 P).card) :=
      mul_le_mul' le_rfl (volume_coveredRegion_le_two _)
    _ = _ := by
      rw [rgTorusCutOpenPlanarEdges_card, rgTorusPatternSupport_card,
        rgTorusPatternSize]
      simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Insets of vertices lost to a width-ten cut lie inside the pattern
covered region and the width-fourteen boundary neighborhood. The inset is
inside its triangle, and each triangle has diameter at most eight in the
torus metric (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_lostVertexInsetUnion_subset
    (T : RGTorusShape) (P : RGTorusPattern T) (τ : TorusCutPhase)
    (κ : ℝ) (hκ : 14 ≤ κ) :
    rgTorusVertexInsetUnion T
        (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)) ⊆
      rgTorusCoveredRegion T P ∩ rgTorusCutBoundaryNeighborhood T τ κ := by
  classical
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hxInset⟩ := Set.mem_iUnion₂.mp hx
  have hvLost : v ∈ torusCutLostVertices T τ 10
      (rgTorusPatternSupport P) := hv
  have hvSupport : v ∈ rgTorusPatternSupport P :=
    (Finset.mem_filter.mp hvLost).1
  have hvNear : torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ 10 :=
    (Finset.mem_filter.mp hvLost).2
  have hcovered := rgTorusVertexInsetUnion_subset_coveredRegion T P
  have hzCovered : rgTorusProjection T x ∈ rgTorusCoveredRegion T P := by
    apply hcovered
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨v, hvSupport, hxInset⟩, rfl⟩
  let rep := quotientHexRepresentative (rgPeriodLattice T.basis) v
  have hxTri : x ∈ triangleRegion rep := coverageInset_subset rep hxInset
  have hcTri : triangleCenter rep ∈ triangleRegion rep := by
    apply (mem_triangleRegion_iff rep (triangleCenter rep)).mpr
    rcases rep with ⟨⟨a,b⟩,c⟩
    cases c <;> simp [triangleCenter, latticePoint] <;> norm_num
  have hxAnchor := triangleRegion_anchor_dist_le_two rep hxTri
  have hcAnchor := triangleRegion_anchor_dist_le_two rep hcTri
  have hdist : dist (diagonalEuclidean x) (diagonalEuclidean (triangleCenter rep)) ≤ 4 := by
    calc
      _ ≤ dist (diagonalEuclidean x) (diagonalEuclidean (latticePoint rep.1)) +
          dist (diagonalEuclidean (latticePoint rep.1))
            (diagonalEuclidean (triangleCenter rep)) := dist_triangle _ _ _
      _ ≤ 2 + 2 := add_le_add hxAnchor (by simpa [dist_comm] using hcAnchor)
      _ = 4 := by norm_num
  have hxc : periodDistance true x (triangleCenter rep) ≤ 4 := by
    rw [periodDistance_eq_orthonormal_dist]
    simpa [diagonalEuclideanEquiv_apply] using hdist
  obtain ⟨y, hy, hcy⟩ := hvNear
  have hcy' : periodDistance true (triangleCenter rep) y ≤ 10 := by
    simpa [torusCutVertexLift, rep] using hcy
  have hcx : periodDistance true (triangleCenter rep) x ≤ 4 := by
    rw [periodDistance_eq_orthonormal_dist] at hxc ⊢
    simpa [dist_comm] using hxc
  have hxy : periodDistance true x y ≤
      periodDistance true x (triangleCenter rep) +
        periodDistance true (triangleCenter rep) y := by
    rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist,
      periodDistance_eq_orthonormal_dist]
    exact dist_triangle _ _ _
  have hxLayer : x ∈ torusCutBoundaryLayer T.basis τ κ := by
    refine ⟨y, hy, ?_⟩
    calc
      _ ≤ 4 + 10 := hxy.trans (add_le_add hxc hcy')
      _ = 14 := by norm_num
      _ ≤ κ := hκ
  exact ⟨hzCovered, ⟨x, rfl, hxLayer⟩⟩

/-- One area-averaged cut controls both its boundary strip and its lost
support vertices. The vertex estimate follows by charging each lost
vertex's fixed-area inset to the same strip; the whole pattern area is at
most a constant times the support size (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_areaAverage_cut_area_and_count
    (T : RGTorusShape) (H : ℝ) (hH : 0 ≤ H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκwide : 14 ≤ κ) :
    ∃ τ : TorusCutPhase,
      rgTorusArea T (rgTorusCoveredRegion T P ∩
        rgTorusCutBoundaryNeighborhood T τ κ) ≤
          ENNReal.ofReal (12 * H * κ / (T.scale : ℝ)) *
            rgTorusArea T (rgTorusCoveredRegion T P) ∧
      ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
        16 * (12 * H * κ / (T.scale : ℝ)) *
          (rgTorusPatternSupport P).card := by
  let W := rgTorusCoveredRegion T P
  let δ := 12 * H * κ / (T.scale : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hmeas : MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' W) := by
    exact rgTorusCoveredRegion_halfOpenCell_measurable T P
  obtain ⟨τ, hcut⟩ := rgTorusArea_cutBoundary_some_phase T H hH
    hshape W hmeas κ hκ
  have hstrip := torusEntropyPatches_lostVertexInsetUnion_subset
    T P τ κ hκwide
  have hInset : rgTorusArea T
      (rgTorusVertexInsetUnion T
        (torusCutLostVertices T τ 10 (rgTorusPatternSupport P))) ≤
      ENNReal.ofReal δ * rgTorusArea T W := by
    calc
      _ ≤ rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) :=
        rgTorusArea_mono T hstrip
      _ ≤ _ := by simpa [W, δ] using hcut
  have hInsetEq := rgTorusArea_vertexInsetUnion T
    (torusCutLostVertices T τ 10 (rgTorusPatternSupport P))
  have hwhole := rgTorusCoveredRegion_area_le_support T P
  have hcountEN :
      (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) *
          (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card ≤
        ENNReal.ofReal δ *
          (ENNReal.ofReal (1 / Real.sqrt 3) *
            (rgTorusPatternSupport P).card) := by
    calc
      _ = rgTorusArea T (rgTorusVertexInsetUnion T
          (torusCutLostVertices T τ 10 (rgTorusPatternSupport P))) := by
            rw [hInsetEq]
      _ ≤ _ := hInset.trans (mul_le_mul' le_rfl hwhole)
  have hcountReal := ENNReal.toReal_mono (by finiteness) hcountEN
  have hJ : 0 ≤ 1 / Real.sqrt 3 := by positivity
  have hδ' : 0 ≤ δ := hδ
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hJ,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16),
    ENNReal.toReal_ofReal hδ', ENNReal.toReal_natCast] at hcountReal
  have hJpos : 0 < 1 / Real.sqrt 3 := by positivity
  have hscale := mul_le_mul_of_nonneg_left hcountReal
    (by positivity : 0 ≤ 16 / (1 / Real.sqrt 3))
  have hrealCount :
      ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
        16 * δ * (rgTorusPatternSupport P).card := by
    calc
      _ = (16 / (1 / Real.sqrt 3)) *
          ((1 / Real.sqrt 3) * (1 / 16) *
            (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card) := by
              field_simp [hJpos.ne'] <;> ring
      _ ≤ (16 / (1 / Real.sqrt 3)) *
          (δ * ((1 / Real.sqrt 3) * (rgTorusPatternSupport P).card)) := hscale
      _ = 16 * δ * (rgTorusPatternSupport P).card := by
            field_simp [hJpos.ne'] <;> ring
  exact ⟨τ, by simpa [W, δ] using hcut, by simpa [δ] using hrealCount⟩

/-- Choose one area-averaged cut and transfer torus fatness to the finite
planar edge-orbit matching, with the same phase controlling both losses
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem torusEntropyPatches_cutOpenFinitePattern_isFat_of_areaAverage
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (hfat : rgIsFatTorusPattern T P ε R)
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H)) :
    ∃ τ : TorusCutPhase,
      IsFat (coveredRegion
        (rgTorusCutOpenPlanarEdges T
          (rgTorusCutPhaseRealRepresentatives τ).1
          (rgTorusCutPhaseRealRepresentatives τ).2 P : Set _))
        ⟨ε.1 + 12 * H * (2 * R.1 + 20) / (T.scale : ℝ) +
            64 * (16 * (12 * H * (2 * R.1 + 20) / (T.scale : ℝ))), by
          have hscale : (0 : ℝ) < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
          have hwidth : 0 < 2 * R.1 + 20 := by linarith [R.2]
          have harea : 0 < 12 * H * (2 * R.1 + 20) / (T.scale : ℝ) := by
            positivity
          have hcount : 0 < 16 * (12 * H * (2 * R.1 + 20) / (T.scale : ℝ)) :=
            mul_pos (by norm_num) harea
          exact add_pos (add_pos ε.2 harea) (mul_pos (by norm_num) hcount)⟩ R := by
  let κ := 2 * R.1 + 20
  let δ := 12 * H * κ / (T.scale : ℝ)
  let κcount := 16 * δ
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith [R.2]
  have hκwide : 14 ≤ κ := by dsimp [κ]; linarith [R.2]
  have hδ : 0 < δ := by
    dsimp [δ, κ]
    have hscale : (0 : ℝ) < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    positivity
  obtain ⟨τ, hcut, hcount⟩ := torusEntropyPatches_areaAverage_cut_area_and_count
    T H hH.le hshape P κ hκ hκwide
  let ab := rgTorusCutPhaseRealRepresentatives τ
  have hphase : (ab.1 : UnitAddCircle) = τ.1 ∧
      (ab.2 : UnitAddCircle) = τ.2 :=
    rgTorusCutPhaseRealRepresentatives_spec τ
  have hwidth : 2 * R.1 + 10 ≤ κ := by dsimp [κ]; linarith [R.2]
  have hstrip : rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10) ⊆
      rgTorusCutBoundaryNeighborhood T τ κ := by
    rintro z ⟨q, hq, y, hy, hyDist⟩
    exact ⟨q, hq, y, hy, le_trans hyDist hwidth⟩
  let δpos : {x : ℝ // 0 < x} := ⟨δ, hδ⟩
  let κpos : {x : ℝ // 0 < x} := ⟨κcount, by
    dsimp [κcount]
    exact mul_pos (by norm_num) hδ⟩
  have hcutArea : rgTorusArea T
      (rgTorusCoveredRegion T P ∩
        rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) ≤
      ENNReal.ofReal δpos.1 * rgTorusArea T (rgTorusCoveredRegion T P) := by
    calc
      _ ≤ rgTorusArea T
          (rgTorusCoveredRegion T P ∩ rgTorusCutBoundaryNeighborhood T τ κ) :=
        rgTorusArea_mono T (by
          intro z hz
          exact ⟨hz.1, hstrip hz.2⟩)
      _ ≤ _ := by simpa [δpos] using hcut
  have hcutCount :
      ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
        κpos.1 * (rgTorusPatternSupport P).card := by
    simpa [κpos, κcount, δ] using hcount
  have hsmall' : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H) := hsmall
  have hfatQ := torusEntropyPatches_cutOpenFinitePattern_isFat
    T H hH hshape P ε R δpos κpos hfat τ ab.1 ab.2 hphase hsmall'
    hcutArea hcutCount
  refine ⟨τ, ?_⟩
  simpa [δ, κ, κcount, δpos, κpos, add_assoc] using hfatQ

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgBerezinTorusKernel_cutOpen_chart_entry`

Lean statement, verbatim:

```lean
theorem rgBerezinTorusKernel_cutOpen_chart_entry
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (p q : HexCoord) (hp : p ∈ V) (hq : q ∈ V) :
    rgBerezinTorusKernel w y
      ((rgBerezinCoordinateIndex T).symm
        (QuotientAddGroup.mk' (rgPeriodLattice T.basis) p))
      ((rgBerezinCoordinateIndex T).symm
        (QuotientAddGroup.mk' (rgPeriodLattice T.basis) q)) =
      ∑ r : Fin 3,
        if q = honeycombNeighborCoord p r then
          rgPlanarBerezinEdgeCoefficient w y
            (blackVertex p, whiteVertex q) else 0
```

* Torus, liquid weights, and twist: `T`, `w`, and `y` determine the actual Berezin kernel and its edge coefficients.
* Local chart: `V` is the finite row window, and `hchart` states quotient injectivity on its union with the one-step neighbor shell. This is the finite-window condition needed for the local kernel identity.
* Matrix coordinates: `p` and `q` are the planar black and white coordinate labels in the embedded chart.
* Conclusion: the actual quotient kernel entry agrees with the planar orientation sum, using the black-neighbor coefficient identity above.
* Source mapping: local kernel identification on retained squares, the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; the twist remains present in `y`.
-/

/-!
## Statement — `rgTorusCutOpenNearBoundaryEdges_card_le_lostBlackVertices`

The declaration is imported from
`TiltedIsing.Impl.RG.TorusFatTransformationBoundaryEdges`. Its verbatim
statement and source-clause mapping are recorded in that module.

## Statement — `rgTorusCutOpenNearBoundaryEdges_area_le_lostBlackVertices`

The declaration is imported from
`TiltedIsing.Impl.RG.TorusFatTransformationBoundaryEdges`. Its verbatim
statement and source-clause mapping are recorded in that module.
-/

/-!
## Statement — `torusEntropyPatches_boundaryCut_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_boundaryCut_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ T : RGTorusShape, T ∈ F.tori →
      ∀ L : ℝ, 0 ≤ L →
        (∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
          torusCutMeasure
            {τ | torusCutVertexLift T v ∈ torusCutBoundaryLayer T.basis τ L} ≤
              ENNReal.ofReal (C * L / (T.scale : ℝ))) ∧
        (∀ S : Finset (QuotientHexVertex (rgPeriodLattice T.basis)),
          ∃ τ : TorusCutPhase,
            ((torusCutLostVertices T τ L S).card : ℝ) ≤
              C * L / (T.scale : ℝ) * S.card)
```

* Admissible family: `F : RGAdmissible Ξ`.
* Bounded-shape constant: `F.shapeConstant` and `F.shapeConstant_pos` specialize the boundary-cut result.
* Allowed torus: `T ∈ F.tori` appears before the scale and support quantifiers.
* Patch width and its sign condition: `L : ℝ` and `0 ≤ L`.
* Individual-vertex boundary probability: the first inner conjunct bounds the translated-cut loss by `C L / T.scale`.
* Finite support and selected cut: the last conjunct supplies `τ` and bounds lost vertices by `(C L / T.scale) * S.card`.

## Statement — `torusEntropyPatches_localData_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_localData_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hsmall : R.1 < (T.scale : ℝ) / (3 * F.shapeConstant))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          Wf = rgTorusBallUnion T centers R.1 ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          (∀ c ∈ centers, ∃ q : DiagonalPoint,
              rgTorusProjection T q = c ∧
              Set.InjOn (rgTorusProjection T)
                {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2} ∧
              rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card
```

* General coefficients and bounded-shape data: `F`, `hT`, and `T ∈ F.tori`.
* Torus pattern: `P : RGTorusPattern T`, whose support is the finite quotient vertex set used for the cut loss.
* Fatness parameters: positive `ε` and `R`, with `hfat : rgIsFatTorusPattern T P ε R`.
* Systole condition: `hsmall` is the radius bound needed for injective half-radius charts.
* Boundary width: `L` and `hL : 0 ≤ L` determine the translated cut loss.
* Fat core and exceptional region: `Wf`, `Wboundary`, their decomposition, and the area loss appear in the first three conclusion clauses.
* Embedded local charts and support containment: the center clause gives the quotient projection, injectivity on the half-radius ball, and containment in the covered region.
* Cut estimate: the final clause bounds the finite support vertices lost to the cut.

These are source-route carrier statements, not the node `lem:torus-entropy-patches`.

## Statement — `torusEntropyPatches_retainedSupportVertices_lift_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_retainedSupportVertices_lift_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hsmall : R.1 < (T.scale : ℝ) / (3 * F.shapeConstant))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
        C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card ∧
      ∀ v ∈ rgTorusPatternSupport P,
        v ∉ torusCutLostVertices T τ L (rgTorusPatternSupport P) →
        ∃ x : DiagonalPoint,
          x ∈ rgTorusOpenCutCell T
            (rgTorusCutPhaseRealRepresentatives τ).1
            (rgTorusCutPhaseRealRepresentatives τ).2 ∧
          rgTorusProjection T x =
            rgTorusProjection T (torusCutVertexLift T v)
```

* Admissible coefficient family and allowed torus: `F`, `T`, and `hT`.
* Fat torus pattern and locality regime: `P`, `ε`, `R`, `hsmall`, and `hfat`.
* Cut width: `L` and `hL`.
* Boundary loss: the selected phase `τ` and the cardinality bound, with `C` chosen uniformly from the family shape bound.
* Every retained support vertex: `v`, its support membership, and nonmembership in the lost-vertex set.
* Cut-open lift: `x` lies in the translated open cell and projects to the triangle-center class of `v`.
* Source mapping: discrete support lift after `#boundary-cut`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`]; it does not assert a global planar `IsFat` transfer.

## Statement — `torusEntropyPatches_boundaryCut_area_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_boundaryCut_area_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (L : ℝ) (hL : 0 ≤ L)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L S).card : ℝ) ≤
        C * L / (T.scale : ℝ) * S.card ∧
      rgTorusArea T (rgTorusVertexInsetUnion T
        (torusCutLostVertices T τ L S)) ≤
        (ENNReal.ofReal (1 / Real.sqrt 3) * ENNReal.ofReal (1 / 16)) *
          ENNReal.ofReal (C * L / (T.scale : ℝ) * S.card)
```

* `F`, `T`, and `hT` identify the admissible coefficient family and its allowed torus.
* `L` and `hL` specify the nonnegative cut width; `S` is the finite quotient support.
* The first conclusion conjunct is the boundary-cut vertex-loss estimate.
* The second conclusion conjunct converts that loss to quotient area by the fixed-area inset cells.

## Statement — `torusEntropyPatches_boundaryCut_triangleArea_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_boundaryCut_triangleArea_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (L : ℝ) (hL : 0 ≤ L)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ((torusCutLostVertices T τ L S).card : ℝ) ≤
        C * L / (T.scale : ℝ) * S.card ∧
      rgTorusArea T
        (⋃ v ∈ ((torusCutLostVertices T τ L S) : Set _), rgTorusTriangleCell T v) ≤
        ENNReal.ofReal (1 / Real.sqrt 3) *
          ENNReal.ofReal (C * L / (T.scale : ℝ) * S.card)
```

* `F`, `T`, and `hT` identify the admissible coefficient family and its allowed torus.
* `L` and `hL` specify the nonnegative cut width; `S` is the finite quotient support.
* The selected phase `τ` and first conjunct give the boundary-cut vertex-loss estimate.
* The final conjunct bounds the quotient area of all lost triangle cells by their maximal cell area times the same vertex bound.

## Statement — `torusEntropyPatches_cover_liftedPattern`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cover_liftedPattern
    (η : ℝ) (hη : 0 < η) (L : ℕ+) :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (Q : Finset (HexVertex × HexVertex)),
      (∀ e ∈ Q, honeycomb.Adj e.1 e.2) →
      ∀ ε R : {x : ℝ // 0 < x}, ε.val ≤ ε₀ → R₀ ≤ R.val →
      IsFat (coveredRegion (Q : Set (HexVertex × HexVertex))) ε R →
      ∃ P : Finset HexCoord,
        (∀ p ∈ P, cellTriangles L p ⊆ triangleSupport Q) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
          Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
        (((triangleSupport Q \\ P.biUnion (cellTriangles L)).card : ℝ) ≤
          η * (triangleSupport Q).card) ∧
        (∀ T : PlaneHoneycombMatching,
          (((triangleSupport Q \\
              P.biUnion (coveragePlacedInterior L T)).card : ℝ) ≤
              8 * (η + (L : ℝ)⁻¹) * (triangleSupport Q).card) ∧
          (∀ p ∈ P, ∀ v ∈ coveragePlacedInterior L T p,
            v ∈ coveragePlacedPatch L T p ∧
              ∀ w, honeycomb.Adj v w → w ∈ coveragePlacedPatch L T p))
```

* Coverage tolerance and grid size: `η`, its positivity proof, and `L`.
* Lifted planar pattern: `Q` and its honeycomb-edge condition.
* Sufficient fatness parameters: `ε₀`, `R₀`, and the bounds on `ε` and `R`.
* Lifted pattern fatness: `IsFat (coveredRegion Q) ε R` remains explicit in this helper. `torusEntropyPatches_cutOpenLift_fat_of_admissible` proves fatness of the half-open cut lift; converting it to the finite planar matching `Q` remains part of the node assembly.
* Selected grid squares: `P`, containment in the triangle support, and pairwise disjointness.
* Missed support and patch interiors: the two cardinality estimates and the neighbor closure of placed interiors are the direct `fatCoverage` conclusions.
-/

/-!
## Statement — `torusEntropyPatches_cutOpenLift_fat_of_admissible`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenLift_fat_of_admissible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ τ : TorusCutPhase,
      IsFat (rgTorusHalfOpenLiftRegion T
        (rgTorusCutPhaseRealRepresentatives τ).1
        (rgTorusCutPhaseRealRepresentatives τ).2
        (rgTorusCoveredRegion T P))
        ⟨ε.1 + 12 * F.shapeConstant * (2 * R.1 + L + 10) /
          (T.scale : ℝ), by
            have hwide : 0 < 2 * R.1 + L + 10 := by linarith [R.2]
            have hscale : (0 : ℝ) < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
            apply add_pos ε.2
            apply div_pos
            · exact mul_pos (mul_pos (by norm_num) F.shapeConstant_pos) hwide
            · exact hscale⟩ R
```

* `F`, `T`, and `hT` provide the bounded-shape constant for the admissible family.
* `P`, `ε`, `R`, and `hfat` give the torus fat-support hypothesis.
* `L` and `hL` set the extra cut width used by the vertex-boundary step.
* The existential `τ` is selected by area averaging over a strip of width `2R+L+10`; the lifted region uses its real cut coordinates.
* The planar exceptional fraction is the original `ε` plus `12 F.shapeConstant (2R+L+10)/scale`.

This is a carrier step; it is not the source-facing node `lem:torus-entropy-patches`.
-/

/-!
## Statement — `rgTorusProjection_triangleRegion_eq_of_quotientHex_eq`

Lean statement, verbatim:

```lean
theorem rgTorusProjection_triangleRegion_eq_of_quotientHex_eq
    (T : RGTorusShape) {u v : HexVertex}
    (huv : quotientHex (rgPeriodLattice T.basis) u =
      quotientHex (rgPeriodLattice T.basis) v) :
    rgTorusProjection T '' triangleRegion u =
      rgTorusProjection T '' triangleRegion v
```

* `T` selects the general RG period lattice.
* `u`, `v`, and `huv` specify two representatives of the same quotient triangle.
* Conclusion: their complete closed triangle regions have the same quotient image.
* Source mapping: endpoint-region transfer across period representatives, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusVertexInsetUnion_subset_coveredRegion`

Lean statement, verbatim:

```lean
theorem rgTorusVertexInsetUnion_subset_coveredRegion
    (T : RGTorusShape) (P : RGTorusPattern T) :
    rgTorusVertexInsetUnion T (rgTorusPatternSupport P) ⊆
      rgTorusCoveredRegion T P
```

* `T` and `P` specify the torus and its finite quotient edge pattern.
* The support and its quotient insets are the full carrier, including both colors.
* Conclusion: every projected inset belongs to the covered region of the pattern.
* Source mapping: area/count comparison for support vertices in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `rgTorusCoveredRegion_area_le_support`

Lean statement, verbatim:

```lean
theorem rgTorusCoveredRegion_area_le_support
    (T : RGTorusShape) (P : RGTorusPattern T) :
    rgTorusArea T (rgTorusCoveredRegion T P) ≤
      ENNReal.ofReal (1 / Real.sqrt 3) *
        (rgTorusPatternSupport P).card
```

* `T` and `P` specify the quotient torus and pattern.
* Conclusion: the quotient covered area is at most one fixed triangle-area factor per support vertex.
* Source mapping: bounded area-to-count conversion used at the cut, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_lostVertexInsetUnion_subset`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_lostVertexInsetUnion_subset
    (T : RGTorusShape) (P : RGTorusPattern T) (τ : TorusCutPhase)
    (κ : ℝ) (hκ : 14 ≤ κ) :
    rgTorusVertexInsetUnion T
        (torusCutLostVertices T τ 10 (rgTorusPatternSupport P)) ⊆
      rgTorusCoveredRegion T P ∩ rgTorusCutBoundaryNeighborhood T τ κ
```

* `T`, `P`, and `τ` select the pattern and translated boundary cut.
* The width-ten lost support vertices contribute their full fixed-area insets.
* `κ` and `hκ` provide a boundary neighborhood wide enough to include each inset.
* Conclusion: those insets lie in the same covered region and cut strip.
* Source mapping: cut-boundary support loss and local area conversion, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_areaAverage_cut_area_and_count`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_areaAverage_cut_area_and_count
    (T : RGTorusShape) (H : ℝ) (hH : 0 ≤ H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκwide : 14 ≤ κ) :
    ∃ τ : TorusCutPhase,
      rgTorusArea T (rgTorusCoveredRegion T P ∩
        rgTorusCutBoundaryNeighborhood T τ κ) ≤
          ENNReal.ofReal (12 * H * κ / (T.scale : ℝ)) *
            rgTorusArea T (rgTorusCoveredRegion T P) ∧
      ((torusCutLostVertices T τ 10 (rgTorusPatternSupport P)).card : ℝ) ≤
        16 * (12 * H * κ / (T.scale : ℝ)) *
          (rgTorusPatternSupport P).card
```

* `T`, `H`, `hH`, and `hshape` give the torus and bounded-shape area-average regime.
* `P` supplies the covered region and finite support.
* `κ`, `hκ`, and `hκwide` set the common cut strip and ensure it contains width-ten vertex insets.
* The existential `τ` simultaneously satisfies the area-strip and support-count bounds.
* Source mapping: area averaging and cut loss in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## Statement — `torusEntropyPatches_cutOpenFinitePattern_isFat_of_areaAverage`

Lean statement, verbatim:

```lean
theorem torusEntropyPatches_cutOpenFinitePattern_isFat_of_areaAverage
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (hfat : rgIsFatTorusPattern T P ε R)
    (hsmall : 2 * (R.1 + 10) < (T.scale : ℝ) / (3 * H)) :
    ∃ τ : TorusCutPhase,
      IsFat (coveredRegion
        (rgTorusCutOpenPlanarEdges T
          (rgTorusCutPhaseRealRepresentatives τ).1
          (rgTorusCutPhaseRealRepresentatives τ).2 P : Set _))
        ⟨ε.1 + 12 * H * (2 * R.1 + 20) / (T.scale : ℝ) +
            64 * (16 * (12 * H * (2 * R.1 + 20) / (T.scale : ℝ))), by
          have hscale : (0 : ℝ) < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
          have hwidth : 0 < 2 * R.1 + 20 := by linarith [R.2]
          have harea : 0 < 12 * H * (2 * R.1 + 20) / (T.scale : ℝ) := by
            positivity
          have hcount : 0 < 16 * (12 * H * (2 * R.1 + 20) / (T.scale : ℝ)) :=
            mul_pos (by norm_num) harea
          exact add_pos (add_pos ε.2 harea) (mul_pos (by norm_num) hcount)⟩ R
```

* `T`, `H`, `hH`, and `hshape` set the bounded-shape torus regime.
* `P`, `ε`, `R`, `hfat`, and `hsmall` state the fat-pattern and local-chart hypotheses.
* The existential `τ` is the common area-average cut; its real phase representatives define the finite edge-orbit lift.
* Conclusion: that finite planar matching is fat with both same-cut losses included.
* Source mapping: finite lifted pattern fatness immediately before applying `fatCoverage`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/
