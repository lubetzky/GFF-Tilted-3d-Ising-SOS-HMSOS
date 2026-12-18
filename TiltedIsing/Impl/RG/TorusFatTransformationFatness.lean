-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationBallChart
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
import TiltedIsing.Impl.Lozenge.GeometryFatness
import TiltedIsing.Impl.Lozenge.TorusBoundaryLayer
import Mathlib.Tactic

/-! # Area bookkeeping for a cut-open fat region

This module records the area-preserving half-open lift, lifts quotient
fat-ball cores through the cut chart, and transfers fatness with the
area-averaged boundary loss in the source cut-open argument (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open MeasureTheory
open scoped Pointwise

/-- The half-open representative lift of a quotient region under a
translated period cut. -/
@[expose] def rgTorusHalfOpenLiftRegion (T : RGTorusShape) (a b : ℝ)
    (W : Set (RGTorusPlane T)) : Set DiagonalPoint :=
  rgTorusHalfOpenCutCell T a b ∩ (rgTorusProjection T) ⁻¹' W

/-- The half-open lift projects onto the original quotient region. -/
theorem rgTorusHalfOpenLiftRegion_projection_image
    (T : RGTorusShape) (a b : ℝ) (W : Set (RGTorusPlane T)) :
    rgTorusProjection T '' rgTorusHalfOpenLiftRegion T a b W = W := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hz
    obtain ⟨x, hxcell, hxproj⟩ := rgTorus_exists_halfOpenCutRepresentative T a b z
    exact ⟨x, ⟨hxcell, by
      change rgTorusProjection T x ∈ W
      rw [hxproj]
      exact hz⟩, hxproj⟩

/-- The selected half-open representative lift is injectively projected. -/
theorem rgTorusHalfOpenLiftRegion_injOn
    (T : RGTorusShape) (a b : ℝ) (W : Set (RGTorusPlane T)) :
    Set.InjOn (rgTorusProjection T) (rgTorusHalfOpenLiftRegion T a b W) := by
  intro x hx y hy hxy
  exact rgTorusProjection_injOn_halfOpenCutCell T a b hx.1 hy.1 hxy

/-- An injectively projected half-open lift has exactly the quotient
area of its region. -/
theorem rgTorusHalfOpenLiftRegion_area_eq
    (T : RGTorusShape) (a b : ℝ) (W : Set (RGTorusPlane T))
    (hW : MeasurableSet (rgTorusHalfOpenLiftRegion T a b W)) :
    diagonalArea (rgTorusHalfOpenLiftRegion T a b W) = rgTorusArea T W := by
  rw [← rgTorusArea_projection_eq T _ hW
    (rgTorusHalfOpenLiftRegion_injOn T a b W)]
  rw [rgTorusHalfOpenLiftRegion_projection_image]

/-- Quotient area is monotone in the region. -/
theorem rgTorusArea_mono (T : RGTorusShape) {A B : Set (RGTorusPlane T)}
    (hAB : A ⊆ B) : rgTorusArea T A ≤ rgTorusArea T B := by
  rw [rgTorusArea_eq_halfOpen T A, rgTorusArea_eq_halfOpen T B]
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro x hx
  exact ⟨hx.1, hAB hx.2⟩

/-- Quotient area is subadditive under a union. -/
theorem rgTorusArea_union_le (T : RGTorusShape)
    (A B : Set (RGTorusPlane T)) :
    rgTorusArea T (A ∪ B) ≤ rgTorusArea T A + rgTorusArea T B := by
  rw [rgTorusArea_eq_halfOpen T (A ∪ B), rgTorusArea_eq_halfOpen T A,
    rgTorusArea_eq_halfOpen T B]
  unfold diagonalArea
  have hset :
      ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
          (rgTorusProjection T) ⁻¹' (A ∪ B) =
        (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
            (rgTorusProjection T) ⁻¹' A) ∪
          (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
            (rgTorusProjection T) ⁻¹' B) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
    constructor
    · rintro ⟨hf, ha | hb⟩
      · exact Or.inl ⟨hf, ha⟩
      · exact Or.inr ⟨hf, hb⟩
    · rintro (⟨hf, ha⟩ | ⟨hf, hb⟩)
      · exact ⟨hf, Or.inl ha⟩
      · exact ⟨hf, Or.inr hb⟩
  rw [hset]
  calc
    _ ≤ ENNReal.ofReal (1 / Real.sqrt 3) *
        (volume (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
            (rgTorusProjection T) ⁻¹' A) +
          volume (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
            (rgTorusProjection T) ⁻¹' B)) :=
      mul_le_mul' le_rfl (measure_union_le _ _)
    _ = _ := by rw [mul_add]

/-- The continuous period subgroup is countable, as it is the image of the
countable integer period lattice. -/
private theorem rgTorusFat_periodSubgroup_countable (B : RGPeriodBasis) :
    Countable ((rgPeriodLattice B).map realHexHom) := by
  let f : rgPeriodLattice B → (rgPeriodLattice B).map realHexHom := fun p =>
    ⟨realHexHom p.1,
      AddSubgroup.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := AddSubgroup.mem_map.mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  letI : Countable (rgPeriodLattice B) := inferInstance
  exact hf.countable

private def rgTorusFatPeriodSaturation (T : RGTorusShape)
    (A : Set DiagonalPoint) : Set DiagonalPoint :=
  ⋃ t : (rgPeriodLattice T.basis).map realHexHom, t.1 +ᵥ A

private theorem rgTorusFat_preimage_projectedSet (T : RGTorusShape)
    (A : Set DiagonalPoint) :
    (rgTorusProjection T) ⁻¹' (rgTorusProjection T '' A) =
      rgTorusFatPeriodSaturation T A := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hperiod : y - x ∈ (rgPeriodLattice T.basis).map realHexHom :=
      QuotientAddGroup.eq_iff_sub_mem.mp hxy
    have hperiod' : x - y ∈ (rgPeriodLattice T.basis).map realHexHom := by
      simpa using ((rgPeriodLattice T.basis).map realHexHom).neg_mem hperiod
    refine Set.mem_iUnion.mpr ⟨⟨x - y, hperiod'⟩, ?_⟩
    exact ⟨y, hy, by change (x - y) + y = x; abel⟩
  · intro hx
    obtain ⟨t, y, hy, hxy⟩ := Set.mem_iUnion.mp hx
    refine ⟨y, hy, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have heq : y - x = -t.1 := by
      have hxy' : t.1 + y = x := hxy
      calc
        y - x = y - (t.1 + y) := by rw [hxy']
        _ = -t.1 := by abel
    rw [heq]
    exact (rgPeriodLattice T.basis).map realHexHom |>.neg_mem t.2

/-- A translated lozenge image has measurable full preimage: it is the
countable union of period translates of the compact planar lozenge. -/
private theorem rgTorusFat_projectedLozenge_preimage_measurable
    (T : RGTorusShape) (e : HexVertex × HexVertex) :
    MeasurableSet ((rgTorusProjection T) ⁻¹'
      (rgTorusProjection T '' lozengeRegion e)) := by
  rw [rgTorusFat_preimage_projectedSet]
  letI := rgTorusFat_periodSubgroup_countable T.basis
  have htri (v : HexVertex) : MeasurableSet (triangleRegion v) :=
    (isCompact_triangleRegion v).measurableSet
  have hloz : MeasurableSet (lozengeRegion e) :=
    (htri e.1).union (htri e.2)
  exact MeasurableSet.iUnion fun t => hloz.const_vadd t.1

/-- The full preimage of an RG torus pattern's covered region is measurable,
since it is a countable union of period translates of compact lozenges. -/
theorem rgTorusCoveredRegion_preimage_measurable
    (T : RGTorusShape) (P : RGTorusPattern T) :
    MeasurableSet ((rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P) := by
  classical
  have hedge (e : RGTorusEdgeOrbit T) :
      MeasurableSet {x : DiagonalPoint | ∃ p : HexCoord,
        quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
        rgTorusProjection T x ∈ rgTorusProjection T ''
          lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)} := by
    let I : Set HexCoord :=
      {p | quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1}
    letI : Countable I := by infer_instance
    have hEq : {x : DiagonalPoint | ∃ p : HexCoord,
        quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
        rgTorusProjection T x ∈ rgTorusProjection T ''
          lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)} =
      ⋃ p : I, (rgTorusProjection T) ⁻¹'
        (rgTorusProjection T '' lozengeRegion
          (blackVertex p.1, lozengeNeighbor (blackVertex p.1) e.2)) := by
      ext x
      simp [I]
    rw [hEq]
    exact MeasurableSet.iUnion fun p =>
      rgTorusFat_projectedLozenge_preimage_measurable T
        (blackVertex p.1, lozengeNeighbor (blackVertex p.1) e.2)
  have hrewrite :
      (rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P =
        ⋃ e ∈ P.1, {x : DiagonalPoint | ∃ p : HexCoord,
          quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
          rgTorusProjection T x ∈ rgTorusProjection T ''
            lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)} := by
    ext x
    simp [rgTorusCoveredRegion]
  rw [hrewrite]
  exact Finset.measurableSet_biUnion P.1 fun e he => hedge e

/-- A translated half-open cut cell is measurable because its two period
coordinates are continuous. -/
theorem rgTorusHalfOpenCutCell_measurable (T : RGTorusShape) (a b : ℝ) :
    MeasurableSet (rgTorusHalfOpenCutCell T a b) := by
  have hcoord : Measurable fun x : DiagonalPoint => torusCutCoordinates T.basis x := by
    fun_prop [torusCutCoordinates]
  have hfirst : Measurable fun x : DiagonalPoint =>
      (torusCutCoordinates T.basis x).1 := measurable_fst.comp hcoord
  have hsecond : Measurable fun x : DiagonalPoint =>
      (torusCutCoordinates T.basis x).2 := measurable_snd.comp hcoord
  change MeasurableSet
    ({x : DiagonalPoint | (torusCutCoordinates T.basis x).1 ∈ Set.Ico a (a + 1)} ∩
      {x | (torusCutCoordinates T.basis x).2 ∈ Set.Ico b (b + 1)})
  exact (measurableSet_Ico.preimage hfirst).inter
    (measurableSet_Ico.preimage hsecond)

/-- The translated half-open lift of a finite torus pattern is measurable. -/
theorem rgTorusHalfOpenLiftRegion_pattern_measurable
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    MeasurableSet (rgTorusHalfOpenLiftRegion T a b
      (rgTorusCoveredRegion T P)) := by
  rw [rgTorusHalfOpenLiftRegion]
  exact (rgTorusHalfOpenCutCell_measurable T a b).inter
    (rgTorusCoveredRegion_preimage_measurable T P)

/-- The area argument in the source fat-transfer step. Given a cut-open
chart whose lifted ball core is the stated planar union, if the leftover
projects only into the torus exceptional region or its cut strip, then the
lift is `(ε + δ, R)`-fat. The chart remainder inclusion is geometric and is
proved separately (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusFat_cutOpenLift_isFat_of_chartRemainder
    (T : RGTorusShape) (a b : ℝ) (W : Set (RGTorusPlane T))
    (ε R δ : {x : ℝ // 0 < x})
    (Wboundary : Set (RGTorusPlane T)) (cutWidth : ℝ)
    (hboundaryArea : rgTorusArea T Wboundary ≤
      ENNReal.ofReal ε.1 * rgTorusArea T W)
    (hcutArea : rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T
      ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth) ≤
        ENNReal.ofReal δ.1 * rgTorusArea T W)
    (liftCenters : Set DiagonalPoint)
    (hSmeas : MeasurableSet (rgTorusHalfOpenLiftRegion T a b W))
    (hRemainderMeas : MeasurableSet
      (rgTorusHalfOpenLiftRegion T a b W \ triangularBallUnion liftCenters R.1))
    (hcoreSubset : triangularBallUnion liftCenters R.1 ⊆
      rgTorusHalfOpenLiftRegion T a b W)
    (hRemainderImage :
      rgTorusProjection T ''
        (rgTorusHalfOpenLiftRegion T a b W \ triangularBallUnion liftCenters R.1) ⊆
        Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T
          ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth)) :
    IsFat (rgTorusHalfOpenLiftRegion T a b W)
      ⟨ε.1 + δ.1, add_pos ε.2 δ.2⟩ R := by
  let S := rgTorusHalfOpenLiftRegion T a b W
  have hareaS : diagonalArea S = rgTorusArea T W :=
    rgTorusHalfOpenLiftRegion_area_eq T a b W hSmeas
  have hbadArea : diagonalArea (S \ triangularBallUnion liftCenters R.1) ≤
      ENNReal.ofReal (ε.1 + δ.1) * diagonalArea S := by
    have hremInj : Set.InjOn (rgTorusProjection T)
        (S \ triangularBallUnion liftCenters R.1) := by
      intro x hx y hy hxy
      exact rgTorusHalfOpenLiftRegion_injOn T a b W hx.1 hy.1 hxy
    rw [← rgTorusArea_projection_eq T _ hRemainderMeas hremInj]
    calc
      rgTorusArea T
          (rgTorusProjection T '' (S \ triangularBallUnion liftCenters R.1)) ≤
        rgTorusArea T (Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T
          ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth)) :=
            rgTorusArea_mono T hRemainderImage
      _ ≤ rgTorusArea T Wboundary + rgTorusArea T
          (W ∩ rgTorusCutBoundaryNeighborhood T
            ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth) :=
            rgTorusArea_union_le T _ _
      _ ≤ ENNReal.ofReal ε.1 * rgTorusArea T W +
          ENNReal.ofReal δ.1 * rgTorusArea T W := add_le_add hboundaryArea hcutArea
      _ = ENNReal.ofReal (ε.1 + δ.1) * diagonalArea S := by
            rw [ENNReal.ofReal_add ε.2.le δ.2.le, ← hareaS]
            ring
  refine ⟨triangularBallUnion liftCenters R.1,
    S \ triangularBallUnion liftCenters R.1, ?_, ⟨liftCenters, rfl⟩, hbadArea⟩
  ext x
  constructor
  · intro hx
    by_cases hk : x ∈ triangularBallUnion liftCenters R.1
    · exact Or.inl hk
    · exact Or.inr ⟨hx, hk⟩
  · intro hx
    rcases hx with hk | ⟨hs, _⟩
    · exact hcoreSubset hk
    · exact hs

/-- Centres of quotient balls that lie strictly inside one cut cell and
whose radius-`R` balls avoid the cut. -/
def rgTorusCutLiftCenters (T : RGTorusShape) (a b : ℝ)
    (τ : TorusCutPhase) (C : Set (RGTorusPlane T)) (R : ℝ) :
    Set DiagonalPoint :=
  {q | q ∈ rgTorusOpenCutCell T a b ∧
    rgTorusProjection T q ∈ C ∧ q ∉ torusCutBoundaryLayer T.basis τ (R + 10)}

/-- Translating both points by the same vector preserves diagonal distance. -/
private theorem rgTorusPeriodDistance_translate (p q u : DiagonalPoint) :
    periodDistance true (q + (u - p)) u = periodDistance true q p := by
  rcases q with ⟨q₁, q₂⟩
  rcases p with ⟨p₁, p₂⟩
  rcases u with ⟨u₁, u₂⟩
  change Real.sqrt (triangularDistanceSq
      ((q₁, q₂) + ((u₁, u₂) - (p₁, p₂))) (u₁, u₂)) =
    Real.sqrt (triangularDistanceSq (q₁, q₂) (p₁, p₂))
  apply congrArg Real.sqrt
  dsimp [triangularDistanceSq]
  simp
  ring

/-- A ball centred in the cut-lift centre set lies in the half-open lift of
the torus region, provided the quotient balls are contained in that region. -/
theorem rgTorusCutLift_ballUnion_subset_halfOpenLift
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W : Set (RGTorusPlane T)) (C : Set (RGTorusPlane T))
    (R : {x : ℝ // 0 < x})
    (hballs : ∀ c ∈ C, rgTorusBall T c R.1 ⊆ W) :
    triangularBallUnion (rgTorusCutLiftCenters T a b τ C R.1) R.1 ⊆
      rgTorusHalfOpenLiftRegion T a b W := by
  intro x hx
  rcases hx with ⟨q, hq, hxball⟩
  rcases hq with ⟨hqcell, hqC, hqfar⟩
  have hqfarR : q ∉ torusCutBoundaryLayer T.basis τ R.1 := by
    intro hnear
    apply hqfar
    rcases hnear with ⟨y, hycut, hydist⟩
    exact ⟨y, hycut, le_trans hydist (by linarith)⟩
  have hxopen : x ∈ rgTorusOpenCutCell T a b :=
    rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer T τ a b R.1 R.2
      hphase q hqcell hqfarR hxball
  have hxhalf : x ∈ rgTorusHalfOpenCutCell T a b := by
    rcases hxopen with ⟨h₁, h₁', h₂, h₂'⟩
    exact ⟨⟨h₁.le, h₁'⟩, ⟨h₂.le, h₂'⟩⟩
  have hprojball : rgTorusProjection T x ∈ rgTorusBall T
      (rgTorusProjection T q) R.1 := by
    rw [rgTorusBall_eq_projection_image_of_lift T _ q R.1 R.2 rfl]
    exact ⟨x, hxball, rfl⟩
  have hxW : rgTorusProjection T x ∈ W := hballs _ hqC hprojball
  exact ⟨hxhalf, hxW⟩

/-- The planar cut lift retains every point of the fat-ball part that lies
outside the radius-`2R` cut strip. The proof aligns the two witnesses of a
quotient-ball membership by a period and uses the triangle inequality to
show that the aligned centre still avoids the radius-`R` cut layer. -/
theorem rgTorusCutLift_remainder_image_subset
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W Wf Wboundary : Set (RGTorusPlane T))
    (C : Set (RGTorusPlane T)) (R : {x : ℝ // 0 < x})
    (hW : W = Wf ∪ Wboundary)
    (hWf : Wf = rgTorusBallUnion T C R.1)
    (lift : Set DiagonalPoint)
    (hlift : lift ⊆ rgTorusHalfOpenCutCell T a b ∩
      (rgTorusProjection T) ⁻¹' W) :
    rgTorusProjection T ''
      (lift \ triangularBallUnion (rgTorusCutLiftCenters T a b τ C R.1) R.1) ⊆
      Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) := by
  intro z hz
  rcases hz with ⟨x, ⟨hxLift, hxNotCore⟩, rfl⟩
  by_cases hboundary : rgTorusProjection T x ∈ Wboundary
  · exact Or.inl hboundary
  · by_cases hcut : rgTorusProjection T x ∈
        rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)
    · exact Or.inr ⟨(hlift hxLift).2, hcut⟩
    · have hzW : rgTorusProjection T x ∈ W := (hlift hxLift).2
      have hzWf : rgTorusProjection T x ∈ Wf := by
        rw [hW] at hzW
        rcases hzW with h | h
        · exact h
        · exact (hboundary h).elim
      have hzUnion : rgTorusProjection T x ∈ rgTorusBallUnion T C R.1 := by
        rw [hWf] at hzWf
        exact hzWf
      have hzUnion' := hzUnion
      simp only [rgTorusBallUnion, Set.mem_iUnion] at hzUnion'
      rcases hzUnion' with ⟨c, hc, hball⟩
      obtain ⟨q, hqproj⟩ := QuotientAddGroup.mk_surjective c
      have hballImage := (rgTorusBall_eq_projection_image_of_lift T c q R.1 R.2 hqproj)
      rw [hballImage] at hball
      rcases hball with ⟨p, hpball, hpproj⟩
      have hperiod : x - p ∈ (rgPeriodLattice T.basis).map realHexHom := by
        exact (QuotientAddGroup.eq_iff_sub_mem).mp hpproj.symm
      have hxNotLayer : x ∉ torusCutBoundaryLayer T.basis τ (2 * R.1 + 10) := by
        intro hxlayer
        exact hcut ⟨x, rfl, hxlayer⟩
      let q' : DiagonalPoint := q + (x - p)
      have hq'proj : rgTorusProjection T q' = c := by
        rw [← hqproj]
        change QuotientAddGroup.mk q' = QuotientAddGroup.mk q
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        change q' - q ∈ (rgPeriodLattice T.basis).map realHexHom
        dsimp [q']
        have heq : q + (x - p) - q = x - p := by abel
        rw [heq]
        exact hperiod
      have hqx : periodDistance true q' x < R.1 := by
        rw [show periodDistance true q' x = periodDistance true q p by
          dsimp [q']
          exact rgTorusPeriodDistance_translate p q x]
        have hdistBall : periodDistance true p q < R.1 :=
          (mem_triangularBall_iff_periodDistance R.2).mp hpball
        have hsymm : periodDistance true q p = periodDistance true p q := by
          rw [periodDistance_eq_orthonormal_dist,
            periodDistance_eq_orthonormal_dist, dist_comm]
        rw [hsymm]
        exact hdistBall
      have hxopen : x ∈ rgTorusOpenCutCell T a b := by
        have hab : ((a : UnitAddCircle), (b : UnitAddCircle)) = τ :=
          Prod.ext hphase.1 hphase.2
        have hcut' := hcut
        rw [← hab] at hcut'
        have hcanonical := rgTorusHalfOpenCutLift_mem_open_of_not_neighborhood
          T a b (2 * R.1 + 10) (by nlinarith [R.2]) (rgTorusProjection T x) hcut'
        have hprojEq : rgTorusProjection T
            (rgTorusHalfOpenCutLift T a b (rgTorusProjection T x)) =
              rgTorusProjection T x :=
          rgTorusHalfOpenCutLift_projection T a b (rgTorusProjection T x)
        have hcanonEq := rgTorusProjection_injOn_halfOpenCutCell T a b
            (rgTorusHalfOpenCutLift_mem T a b (rgTorusProjection T x)) (hlift hxLift).1
          hprojEq
        rw [← hcanonEq]
        exact hcanonical
      have hq'open : q' ∈ rgTorusOpenCutCell T a b := by
        have hpositive : 0 < 2 * R.1 + 10 := by nlinarith [R.2]
        have hball2 : q' ∈ triangularBall x (2 * R.1 + 10) :=
          (mem_triangularBall_iff_periodDistance hpositive).mpr
            (lt_of_lt_of_le hqx (by nlinarith [R.2]))
        exact rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer T τ a b
          (2 * R.1 + 10) hpositive hphase x hxopen hxNotLayer hball2
      have hq'far : q' ∉ torusCutBoundaryLayer T.basis τ (R.1 + 10) := by
        intro hlayer
        rcases hlayer with ⟨y, hycut, hydist⟩
        have htriangle : periodDistance true x y ≤
            periodDistance true x q' + periodDistance true q' y := by
          rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist,
            periodDistance_eq_orthonormal_dist]
          exact dist_triangle _ _ _
        have hreverse : periodDistance true x q' = periodDistance true q' x := by
          rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist]
          exact dist_comm _ _
        have hxx : periodDistance true x y < 2 * R.1 + 10 := by
          nlinarith [htriangle, hreverse, hqx, hydist]
        exact hxNotLayer ⟨y, hycut, hxx.le⟩
      have hxCore : x ∈ triangularBallUnion
          (rgTorusCutLiftCenters T a b τ C R.1) R.1 := by
        refine ⟨q', ⟨hq'open, ?_, hq'far⟩, ?_⟩
        · rw [hq'proj]
          exact hc
        · have hqx' : periodDistance true x q' < R.1 := by
            rw [periodDistance_eq_orthonormal_dist, dist_comm]
            simpa only [periodDistance_eq_orthonormal_dist] using hqx
          exact (mem_triangularBall_iff_periodDistance R.2).mpr hqx'
      exact (hxNotCore hxCore).elim

/-- A planar diagonal ball is open, by continuity of its squared distance. -/
theorem isOpen_triangularBall (c : DiagonalPoint) (r : ℝ) (hr : 0 < r) :
    IsOpen (triangularBall c r) := by
  have hcont : Continuous fun p : DiagonalPoint => triangularDistanceSq p c := by
    fun_prop [triangularDistanceSq]
  have hopen : IsOpen {p : DiagonalPoint | triangularDistanceSq p c < r ^ 2} :=
    isOpen_lt hcont continuous_const
  have hset : triangularBall c r =
      {p : DiagonalPoint | triangularDistanceSq p c < r ^ 2} := by
    ext p
    simp [triangularBall, hr]
  rw [hset]
  exact hopen

/-- A union of equal-radius planar balls is open. -/
theorem isOpen_triangularBallUnion (C : Set DiagonalPoint) (r : ℝ) (hr : 0 < r) :
    IsOpen (triangularBallUnion C r) := by
  rw [show triangularBallUnion C r = ⋃ c : {c : DiagonalPoint // c ∈ C},
      triangularBall c.1 r by
        ext x
        simp [triangularBallUnion]]
  exact isOpen_iUnion fun c => isOpen_triangularBall c.1 r hr

/-- Transfer a quotient fat decomposition through the translated cut cell.
The cut-area estimate uses the width `2R`: balls outside that strip lift to
planar radius-`R` balls, while the rest is charged to the strip. The two
measurability clause is a proof-side chart condition needed by the exact
quotient-area change of variables (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusFat_cutOpenLift_isFat
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W : Set (RGTorusPlane T)) (ε R δ : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorus T W ε R)
    (hcutArea : rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ
      (2 * R.1 + 10)) ≤ ENNReal.ofReal δ.1 * rgTorusArea T W)
    (hSmeas : MeasurableSet (rgTorusHalfOpenLiftRegion T a b W)) :
    IsFat (rgTorusHalfOpenLiftRegion T a b W)
      ⟨ε.1 + δ.1, add_pos ε.2 δ.2⟩ R := by
  rcases hfat with ⟨Wf, Wboundary, hW, ⟨centers, hWf⟩, hboundaryArea⟩
  let liftCenters := rgTorusCutLiftCenters T a b τ centers R.1
  have hballs : ∀ c ∈ centers, rgTorusBall T c R.1 ⊆ W := by
    intro c hc z hz
    rw [hW]
    left
    rw [hWf]
    simp only [rgTorusBallUnion, Set.mem_iUnion]
    exact ⟨c, hc, hz⟩
  have hcoreSubset : triangularBallUnion liftCenters R.1 ⊆
      rgTorusHalfOpenLiftRegion T a b W := by
    exact rgTorusCutLift_ballUnion_subset_halfOpenLift T a b τ hphase W
      centers R hballs
  have hRemainderMeas : MeasurableSet
      (rgTorusHalfOpenLiftRegion T a b W \
        triangularBallUnion liftCenters R.1) :=
    hSmeas.diff (isOpen_triangularBallUnion liftCenters R.1 R.2).measurableSet
  have hRemainderImage : rgTorusProjection T ''
      (rgTorusHalfOpenLiftRegion T a b W \
        triangularBallUnion liftCenters R.1) ⊆
      Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) := by
    apply rgTorusCutLift_remainder_image_subset T a b τ hphase W Wf
      Wboundary centers R hW hWf (rgTorusHalfOpenLiftRegion T a b W)
      (Set.Subset.rfl)
  have hphasePair : ((a : UnitAddCircle), (b : UnitAddCircle)) = τ :=
    Prod.ext hphase.1 hphase.2
  have hcutArea' : rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T
      ((a : UnitAddCircle), (b : UnitAddCircle)) (2 * R.1 + 10)) ≤
      ENNReal.ofReal δ.1 * rgTorusArea T W := by
    rw [hphasePair]
    exact hcutArea
  have hRemainderImage' := hRemainderImage
  rw [← hphasePair] at hRemainderImage'
  exact rgTorusFat_cutOpenLift_isFat_of_chartRemainder T a b W ε R δ
    Wboundary (2 * R.1 + 10) hboundaryArea hcutArea' liftCenters
    hSmeas (by simpa [liftCenters] using hRemainderMeas) hcoreSubset
    (by simpa [liftCenters] using hRemainderImage')

/-- Apply area averaging to a fat torus pattern and transfer it through a
translated cut. The averaging strip may be wider than `2R`, to allow one
phase to serve the separate support-vertex boundary estimate in the entropy
patch argument (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusFat_cutOpenLift_isFat_of_areaAverage
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (κ : ℝ) (hκ : 0 ≤ κ) (hwide : 2 * R.1 + 10 ≤ κ) :
    ∃ τ : TorusCutPhase,
      IsFat
        (rgTorusHalfOpenLiftRegion T
          (rgTorusCutPhaseRealRepresentatives τ).1
          (rgTorusCutPhaseRealRepresentatives τ).2
          (rgTorusCoveredRegion T P))
        ⟨ε.1 + 12 * H * κ / (T.scale : ℝ), by
          have hδ : 0 < 12 * H * κ / (T.scale : ℝ) := by
            have hκpos : 0 < κ := lt_of_lt_of_le (by nlinarith [R.2]) hwide
            positivity
          exact add_pos ε.2 hδ⟩ R := by
  let W := rgTorusCoveredRegion T P
  let δ : {x : ℝ // 0 < x} := ⟨12 * H * κ / (T.scale : ℝ), by
    have hκpos : 0 < κ := lt_of_lt_of_le (by nlinarith [R.2]) hwide
    positivity⟩
  have hbaseMeas : MeasurableSet
      (ZSpan.fundamentalDomain (rgTorusPeriodBasis T.basis) ∩
        (rgTorusProjection T) ⁻¹' W) := by
    exact rgTorusCoveredRegion_halfOpenCell_measurable T P
  obtain ⟨τ, hcutWide⟩ := rgTorusArea_cutBoundary_some_phase T H hH.le
    hshape W hbaseMeas κ hκ
  have hstrip : rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10) ⊆
      rgTorusCutBoundaryNeighborhood T τ κ := by
    rintro z ⟨q, hqproj, hqLayer⟩
    rcases hqLayer with ⟨y, hy, hydist⟩
    exact ⟨q, hqproj, y, hy, le_trans hydist hwide⟩
  have hcut : rgTorusArea T (W ∩
      rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) ≤
      ENNReal.ofReal δ.1 * rgTorusArea T W := by
    calc
      rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10)) ≤
        rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ κ) :=
          rgTorusArea_mono T (by
            intro z hz
            exact ⟨hz.1, hstrip hz.2⟩)
      _ ≤ ENNReal.ofReal δ.1 * rgTorusArea T W := by
        simpa [δ] using hcutWide
  let ab := rgTorusCutPhaseRealRepresentatives τ
  have hphase : (ab.1 : UnitAddCircle) = τ.1 ∧
      (ab.2 : UnitAddCircle) = τ.2 :=
    rgTorusCutPhaseRealRepresentatives_spec τ
  have hSmeas : MeasurableSet
      (rgTorusHalfOpenLiftRegion T ab.1 ab.2 W) := by
    exact rgTorusHalfOpenLiftRegion_pattern_measurable T ab.1 ab.2 P
  have htrans := rgTorusFat_cutOpenLift_isFat T ab.1 ab.2 τ hphase W ε R δ
    hfat hcut hSmeas
  exact ⟨τ, by simpa [W, δ, ab] using htrans⟩

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusFat_cutOpenLift_isFat_of_chartRemainder`

Lean statement, verbatim:

```lean
theorem rgTorusFat_cutOpenLift_isFat_of_chartRemainder
    (T : RGTorusShape) (a b : ℝ) (W : Set (RGTorusPlane T))
    (ε R δ : {x : ℝ // 0 < x})
    (Wboundary : Set (RGTorusPlane T)) (cutWidth : ℝ)
    (hboundaryArea : rgTorusArea T Wboundary ≤
      ENNReal.ofReal ε.1 * rgTorusArea T W)
    (hcutArea : rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T
      ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth) ≤
        ENNReal.ofReal δ.1 * rgTorusArea T W)
    (liftCenters : Set DiagonalPoint)
    (hSmeas : MeasurableSet (rgTorusHalfOpenLiftRegion T a b W))
    (hRemainderMeas : MeasurableSet
      (rgTorusHalfOpenLiftRegion T a b W \\ triangularBallUnion liftCenters R.1))
    (hcoreSubset : triangularBallUnion liftCenters R.1 ⊆
      rgTorusHalfOpenLiftRegion T a b W)
    (hRemainderImage :
      rgTorusProjection T ''
        (rgTorusHalfOpenLiftRegion T a b W \\ triangularBallUnion liftCenters R.1) ⊆
        Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T
          ((a : UnitAddCircle), (b : UnitAddCircle)) cutWidth)) :
    IsFat (rgTorusHalfOpenLiftRegion T a b W)
      ⟨ε.1 + δ.1, add_pos ε.2 δ.2⟩ R
```

* The torus exceptional region and its area: `Wboundary` and `hboundaryArea` are the exceptional-area clause from torus fatness.
* Cut loss: `hcutArea` bounds the quotient area in the selected cut strip.
* Half-open lift: `rgTorusHalfOpenLiftRegion T a b W` is the translated fundamental-cell representative set; `hSmeas` permits exact area comparison.
* Retained planar ball core: `liftCenters` and `hcoreSubset` place the planar ball union inside the cut lift.
* Leftover geometry: `hRemainderImage` states the still-needed chart containment into the torus exceptional region plus cut strip.
* Conclusion: the exceptional allowance increases by the cut loss `δ`, and `R` is unchanged.

-/

/-!
## Statements — cut-open fatness carriers

### `rgTorusCutLift_ballUnion_subset_halfOpenLift`

```lean
theorem rgTorusCutLift_ballUnion_subset_halfOpenLift
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W : Set (RGTorusPlane T)) (C : Set (RGTorusPlane T))
    (R : {x : ℝ // 0 < x})
    (hballs : ∀ c ∈ C, rgTorusBall T c R.1 ⊆ W) :
    triangularBallUnion (rgTorusCutLiftCenters T a b τ C R.1) R.1 ⊆
      rgTorusHalfOpenLiftRegion T a b W
```

* The translated open cell is fixed by `a`, `b`, and `hphase`.
* `C` is the quotient center set; `hballs` says its radius-`R` balls lie in `W`.
  * `rgTorusCutLiftCenters` selects centers whose planar lifts lie in the open cell and avoid the radius-`R+10` cut layer.
* The conclusion puts the lifted planar ball core inside the half-open lift of `W`.

### `rgTorusCutLift_remainder_image_subset`

```lean
theorem rgTorusCutLift_remainder_image_subset
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W Wf Wboundary : Set (RGTorusPlane T))
    (C : Set (RGTorusPlane T)) (R : {x : ℝ // 0 < x})
    (hW : W = Wf ∪ Wboundary)
    (hWf : Wf = rgTorusBallUnion T C R.1)
    (lift : Set DiagonalPoint)
    (hlift : lift ⊆ rgTorusHalfOpenCutCell T a b ∩
      (rgTorusProjection T) ⁻¹' W) :
    rgTorusProjection T ''
      (lift \ triangularBallUnion (rgTorusCutLiftCenters T a b τ C R.1) R.1) ⊆
      Wboundary ∪ (W ∩ rgTorusCutBoundaryNeighborhood T τ (2 * R.1 + 10))
```

* `hW` and `hWf` are the fat decomposition and its radius-`R` quotient-ball description.
* `lift` and `hlift` select representatives in the translated cell that project into `W`.
* A remainder point is either in `Wboundary` or within `2R+10` of the quotient cut boundary.
* The proof aligns the quotient-ball witness by a period and uses the quotient-metric triangle inequality.

### `rgTorusFat_cutOpenLift_isFat`

```lean
theorem rgTorusFat_cutOpenLift_isFat
    (T : RGTorusShape) (a b : ℝ) (τ : TorusCutPhase)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (W : Set (RGTorusPlane T)) (ε R δ : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorus T W ε R)
    (hcutArea : rgTorusArea T (W ∩ rgTorusCutBoundaryNeighborhood T τ
      (2 * R.1 + 10)) ≤ ENNReal.ofReal δ.1 * rgTorusArea T W)
    (hSmeas : MeasurableSet (rgTorusHalfOpenLiftRegion T a b W)) :
    IsFat (rgTorusHalfOpenLiftRegion T a b W)
      ⟨ε.1 + δ.1, add_pos ε.2 δ.2⟩ R
```

* `hfat` supplies the torus fat decomposition and exceptional-area bound.
* `hcutArea` bounds the portion of `W` within the radius-`2R+10` cut strip.
* `hSmeas` permits the exact area transfer between the half-open lift and quotient region.
* The conclusion is planar `IsFat` with the two exceptional losses added.

### `rgTorusFat_cutOpenLift_isFat_of_areaAverage`

```lean
theorem rgTorusFat_cutOpenLift_isFat_of_areaAverage
    (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R)
    (κ : ℝ) (hκ : 0 ≤ κ) (hwide : 2 * R.1 + 10 ≤ κ) :
    ∃ τ : TorusCutPhase,
      IsFat
        (rgTorusHalfOpenLiftRegion T
          (rgTorusCutPhaseRealRepresentatives τ).1
          (rgTorusCutPhaseRealRepresentatives τ).2
          (rgTorusCoveredRegion T P))
        ⟨ε.1 + 12 * H * κ / (T.scale : ℝ), by
          have hδ : 0 < 12 * H * κ / (T.scale : ℝ) := by
            have hκpos : 0 < κ := lt_of_lt_of_le (by nlinarith [R.2]) hwide
            positivity
          exact add_pos ε.2 hδ⟩ R
```

* The shape bound `H`, pattern fatness `hfat`, and strip width `κ` are the hypotheses.
* `τ` is selected by the area average; the cut-cell coordinates are its real representatives.
* The exceptional fraction increases by `12 H κ / scale`; choosing `κ = 2R + L + 10` gives the source-order `(R+L)/n` loss with the fixed lozenge margin.

### Measurability carriers

```lean
theorem rgTorusCoveredRegion_preimage_measurable
    (T : RGTorusShape) (P : RGTorusPattern T) :
    MeasurableSet ((rgTorusProjection T) ⁻¹' rgTorusCoveredRegion T P)

theorem rgTorusHalfOpenCutCell_measurable (T : RGTorusShape) (a b : ℝ) :
    MeasurableSet (rgTorusHalfOpenCutCell T a b)

theorem rgTorusHalfOpenLiftRegion_pattern_measurable
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    MeasurableSet (rgTorusHalfOpenLiftRegion T a b
      (rgTorusCoveredRegion T P))
```

The full pattern preimage is a countable union of period translates of compact lozenges; the cut cell is the preimage of two half-open intervals under continuous period coordinates.

### Open planar ball measurability

```lean
theorem isOpen_triangularBall (c : DiagonalPoint) (r : ℝ) (hr : 0 < r) :
    IsOpen (triangularBall c r)

theorem isOpen_triangularBallUnion (C : Set DiagonalPoint) (r : ℝ) (hr : 0 < r) :
    IsOpen (triangularBallUnion C r)
```

* `c`, `C`, and `r` are the planar center, center family, and positive radius.
* Both balls and their arbitrary union are open by continuity of the squared diagonal distance.
* These measurability carriers make the leftover portion of the lifted region measurable from `hSmeas` alone.

-/
