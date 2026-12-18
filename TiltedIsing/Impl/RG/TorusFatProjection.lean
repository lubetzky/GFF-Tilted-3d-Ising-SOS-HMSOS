-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationBallChart
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.Lozenge.GeometryFatness
import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
import TiltedIsing.Impl.Lozenge.GeometryTilingClosureLocality
import TiltedIsing.Impl.Lozenge.TorusHeight
import TiltedIsing.Impl.RG.TorusEntropyPatches
import TiltedIsing.Impl.RG.TorusFatTransformationFatness
import Mathlib.Tactic

/-! # Fatness under projection of a planar pattern

The covered region and its area pass to every quotient shape when the
projected support is embedded. Projected balls use arbitrary lifts, so they
remain valid when they wrap around the torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open MeasureTheory
open scoped Pointwise

private theorem rgTorusProjection_add_realHex_of_mem_period
    (T : RGTorusShape) {t : HexCoord}
    (ht : t ∈ rgPeriodLattice T.basis) (x : DiagonalPoint) :
    rgTorusProjection T (x + realHex t) = rgTorusProjection T x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change x + realHex t - x ∈ (rgPeriodLattice T.basis).map realHexHom
  rw [show x + realHex t - x = realHex t by abel]
  exact AddSubgroup.mem_map.mpr ⟨t, ht, rfl⟩

private theorem rgTorusProjection_image_lozengeRegion_eq_of_black_lift
    (T : RGTorusShape) (p q : HexCoord) (i : Fin 3)
    (hpq : quotientHex (rgPeriodLattice T.basis) (blackVertex p) =
      quotientHex (rgPeriodLattice T.basis) (blackVertex q)) :
    rgTorusProjection T '' lozengeRegion
        (blackVertex p, lozengeNeighbor (blackVertex p) i) =
      rgTorusProjection T '' lozengeRegion
        (blackVertex q, lozengeNeighbor (blackVertex q) i) := by
  have hperiod : p - q ∈ rgPeriodLattice T.basis := by
    have h := (quotientHex_eq_iff (rgPeriodLattice T.basis)
      (blackVertex p) (blackVertex q)).mp hpq
    simpa [blackVertex] using h.1
  let t := p - q
  have hblack : blackVertex p = translateHex t (blackVertex q) := by
    apply Prod.ext
    · change p = q + (p - q)
      abel
    · rfl
  have hedge : (blackVertex p, lozengeNeighbor (blackVertex p) i) =
      translatedEdge t (blackVertex q, lozengeNeighbor (blackVertex q) i) := by
    apply Prod.ext
    · exact hblack
    · rw [hblack, lozengeNeighbor_translate]
      simp [translatedEdge]
  rw [hedge]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - realHex t, ?_, ?_⟩
    · have hx' : x - realHex t + realHex t ∈
          lozengeRegion (translatedEdge t
            (blackVertex q, lozengeNeighbor (blackVertex q) i)) := by
        simpa [sub_add_cancel] using hx
      exact (lozengeRegion_translate_mem t
        (blackVertex q, lozengeNeighbor (blackVertex q) i) _).mp hx'
    · have hproj : rgTorusProjection T (x - realHex t) = rgTorusProjection T x := by
        calc
          rgTorusProjection T (x - realHex t) =
              rgTorusProjection T ((x - realHex t) + realHex t) :=
            (rgTorusProjection_add_realHex_of_mem_period T hperiod _).symm
          _ = rgTorusProjection T x := by
            congr 1
            abel
      exact hproj
  · rintro ⟨x, hx, hzx⟩
    refine ⟨x + realHex t, ?_, ?_⟩
    · exact (lozengeRegion_translate_mem t
        (blackVertex q, lozengeNeighbor (blackVertex q) i) x).mpr hx
    · rw [rgTorusProjection_add_realHex_of_mem_period T hperiod]
      exact hzx

private theorem rgPlanarEdgeOrbit_lift_eq (T : RGTorusShape)
    (e : HexVertex × HexVertex) (hblack : e.1.2 = true)
    (hadj : honeycomb.Adj e.1 e.2) :
    (blackVertex e.1.1,
      lozengeNeighbor (blackVertex e.1.1) (rgPlanarEdgeOrbit T e).2) = e := by
  have hstart : e.1 = blackVertex e.1.1 := by
    rcases e with ⟨⟨p, b⟩, w⟩
    change b = true at hblack
    subst b
    rfl
  rw [← hstart]
  exact Prod.ext rfl (lozengeNeighbor_edgeOrientation hadj)

private theorem measurableSet_triangularBoundary :
    MeasurableSet triangularBoundary := by
  have hrepr : triangularBoundary = ⋃ m : ℤ,
      ({x : DiagonalPoint | x.1 = (m : ℝ)} ∪
        {x | x.2 = (m : ℝ)} ∪ {x | x.2 = x.1 - m}) := by
    ext x
    simp [triangularBoundary, or_assoc]
  rw [hrepr]
  apply MeasurableSet.iUnion
  intro m
  exact ((isClosed_eq continuous_fst continuous_const).measurableSet.union
    (isClosed_eq continuous_snd continuous_const).measurableSet).union
      (isClosed_eq continuous_snd
        (continuous_fst.sub continuous_const)).measurableSet

private theorem measurableSet_planarCoveredRegion (Q : RGPlanarPattern) :
    MeasurableSet (coveredRegion Q.1.1) := by
  have hcoe : (rgPlanarPatternEdges Q : Set (HexVertex × HexVertex)) = Q.1.1 := by
    ext e
    simp [rgPlanarPatternEdges]
  rw [coveredRegion, ← hcoe]
  exact Finset.measurableSet_biUnion (rgPlanarPatternEdges Q) fun e he =>
    ((isCompact_triangleRegion e.1).measurableSet.union
      (isCompact_triangleRegion e.2).measurableSet)

private theorem rgPlanarPatternSupportFinset_mem_edge
    (Q : RGPlanarPattern) (e : HexVertex × HexVertex)
    (he : e ∈ Q.1.1) {v : HexVertex} (hv : v = e.1 ∨ v = e.2) :
    v ∈ rgPlanarPatternSupportFinset Q := by
  classical
  have hef : e ∈ rgPlanarPatternEdges Q := by
    simpa [rgPlanarPatternEdges] using he
  change v ∈ (rgPlanarPatternEdges Q).biUnion fun e => {e.1, e.2}
  exact Finset.mem_biUnion.mpr ⟨e, hef, by simp [hv]⟩

private theorem planarCoveredRegion_projection_injOn
    {T : RGTorusShape} {Q : RGPlanarPattern}
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset Q : Set HexVertex)) :
    Set.InjOn (rgTorusProjection T)
      (coveredRegion Q.1.1 \ triangularBoundary) := by
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx.1
  obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.mp hy.1
  have hxe' : x ∈ triangleRegion e.1 ∪ triangleRegion e.2 := hxe
  have hyf' : y ∈ triangleRegion f.1 ∪ triangleRegion f.2 := hyf
  obtain ⟨v, hvSupport, hvx⟩ : ∃ v, v ∈ rgPlanarPatternSupportFinset Q ∧
      x ∈ triangleRegion v := by
    rcases hxe' with h | h
    · refine ⟨e.1, ?_, h⟩
      exact rgPlanarPatternSupportFinset_mem_edge Q e he (Or.inl rfl)
    · refine ⟨e.2, ?_, h⟩
      exact rgPlanarPatternSupportFinset_mem_edge Q e he (Or.inr rfl)
  obtain ⟨w, hwSupport, hwy⟩ : ∃ w, w ∈ rgPlanarPatternSupportFinset Q ∧
      y ∈ triangleRegion w := by
    rcases hyf' with h | h
    · refine ⟨f.1, ?_, h⟩
      exact rgPlanarPatternSupportFinset_mem_edge Q f hf (Or.inl rfl)
    · refine ⟨f.2, ?_, h⟩
      exact rgPlanarPatternSupportFinset_mem_edge Q f hf (Or.inr rfl)
  have hperiod : x - y ∈ (rgPeriodLattice T.basis).map realHexHom :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨t, ht, hreal⟩ := AddSubgroup.mem_map.mp hperiod
  have hxy' : x = y + realHex t := by
    change realHex t = x - y at hreal
    calc
      x = (x - y) + y := by abel
      _ = realHex t + y := by rw [hreal]
      _ = y + realHex t := by abel
  have hxt : x ∈ triangleRegion (translateHex t w) := by
    rw [hxy']
    exact (mem_triangleRegion_translate t w y).mpr hwy
  have htrans : v = translateHex t w :=
    triangleRegion_unique_off_boundary hvx hxt hx.2
  have hquot : quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) w := by
    rw [htrans]
    apply (quotientHex_eq_iff (rgPeriodLattice T.basis) _ _).mpr
    constructor
    · simpa [translateHex] using ht
    · simp [translateHex]
  have hvw : v = w := hi hvSupport hwSupport hquot
  have htranslate : translateHex t w = w := htrans.symm.trans hvw
  have hcoord := congrArg (fun z : HexVertex => z.1) htranslate
  have hsum : t + w.1 = (0 : HexCoord) + w.1 := by
    simpa [translateHex] using hcoord
  have ht0 : t = 0 := add_right_cancel hsum
  calc
    x = y + realHex t := hxy'
    _ = y := by rw [ht0]; simp [realHex]

/-- The quotient covered region of an embedded planar pattern is the image
of its planar covered region. -/
theorem region_of_projection {T : RGTorusShape} {P : RGTorusPattern T}
    {Q : RGPlanarPattern}
    (hq : torusFirstStepPlanarPatternProjection T Q = some P) :
    rgTorusCoveredRegion T P =
      rgTorusProjection T '' coveredRegion Q.1.1 := by
  classical
  obtain ⟨hi, hP⟩ :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mp hq
  have hEdges : P.1 = (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) := by
    rw [← hP]
    exact torusFirstStep_projectPlanarPattern_edges T Q hi
  ext x
  change (∃ e ∈ P.1, ∃ p : HexCoord,
      quotientHex (rgPeriodLattice T.basis) (blackVertex p) = e.1.1 ∧
        x ∈ rgTorusProjection T ''
          lozengeRegion (blackVertex p, lozengeNeighbor (blackVertex p) e.2)) ↔
    x ∈ rgTorusProjection T '' coveredRegion Q.1.1
  rw [hEdges]
  constructor
  · rintro ⟨e, he, p, hp, hx⟩
    rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
    have hfset : f ∈ Q.1.1 := by simpa [rgPlanarPatternEdges] using hf
    have hblack := Q.2.2.1 f hfset
    have hadj := Q.1.2.1 f hfset
    have hcanonical : (blackVertex f.1.1,
        lozengeNeighbor (blackVertex f.1.1) (edgeOrientation f.1 f.2)) = f := by
      simpa [rgPlanarEdgeOrbit, hblack] using
        (rgPlanarEdgeOrbit_lift_eq T f hblack hadj)
    have hstart : f.1 = blackVertex f.1.1 :=
      (congrArg Prod.fst hcanonical).symm
    have hpq : quotientHex (rgPeriodLattice T.basis) (blackVertex p) =
        quotientHex (rgPeriodLattice T.basis) f.1 := by
      simpa [rgPlanarEdgeOrbit, hblack] using hp
    have hpq' : quotientHex (rgPeriodLattice T.basis) (blackVertex p) =
        quotientHex (rgPeriodLattice T.basis) (blackVertex f.1.1) :=
      hpq.trans (congrArg (quotientHex (rgPeriodLattice T.basis)) hstart)
    have hx' : x ∈ rgTorusProjection T '' lozengeRegion
        (blackVertex p, lozengeNeighbor (blackVertex p)
          (edgeOrientation f.1 f.2)) := by
      simpa [rgPlanarEdgeOrbit, hblack] using hx
    have hproj := rgTorusProjection_image_lozengeRegion_eq_of_black_lift
      T p f.1.1 (edgeOrientation f.1 f.2) hpq'
    have hxcanonical : x ∈ rgTorusProjection T '' lozengeRegion
        (blackVertex f.1.1,
          lozengeNeighbor (blackVertex f.1.1) (edgeOrientation f.1 f.2)) :=
      by rw [hproj] at hx'; exact hx'
    have hxedge : x ∈ rgTorusProjection T '' lozengeRegion f := by
      rw [hcanonical] at hxcanonical
      exact hxcanonical
    rcases hxedge with ⟨y, hy, hxy⟩
    exact ⟨y, Set.mem_iUnion₂.mpr ⟨f, hfset, hy⟩, hxy⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, hfset, hyf⟩ := Set.mem_iUnion₂.mp hy
    have hf : f ∈ rgPlanarPatternEdges Q := by
      simpa [rgPlanarPatternEdges] using hfset
    have hblack := Q.2.2.1 f hfset
    have hadj := Q.1.2.1 f hfset
    have hcanonical : (blackVertex f.1.1,
        lozengeNeighbor (blackVertex f.1.1) (rgPlanarEdgeOrbit T f).2) = f :=
      rgPlanarEdgeOrbit_lift_eq T f hblack hadj
    have hstart : f.1 = blackVertex f.1.1 := (congrArg Prod.fst hcanonical).symm
    have he : rgPlanarEdgeOrbit T f ∈
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) :=
      Finset.mem_image.mpr ⟨f, hf, rfl⟩
    refine ⟨rgPlanarEdgeOrbit T f, he, f.1.1, ?_, ?_⟩
    · calc
        quotientHex (rgPeriodLattice T.basis) (blackVertex f.1.1) =
            quotientHex (rgPeriodLattice T.basis) f.1 := by rw [← hstart]
        _ = (rgPlanarEdgeOrbit T f).1.1 := by
          simp [rgPlanarEdgeOrbit, hblack]
    · have hycanonical : y ∈ lozengeRegion
          (blackVertex f.1.1,
            lozengeNeighbor (blackVertex f.1.1) (rgPlanarEdgeOrbit T f).2) := by
        exact hcanonical.symm ▸ hyf
      exact ⟨y, hycanonical, rfl⟩

/-- Projection preserves the area of the covered region of an embedded
planar pattern, after its null triangular boundary is removed. -/
theorem area_of_projection {T : RGTorusShape} {P : RGTorusPattern T}
    {Q : RGPlanarPattern}
    (hq : torusFirstStepPlanarPatternProjection T Q = some P) :
    rgTorusArea T (rgTorusCoveredRegion T P) = diagonalArea (coveredRegion Q.1.1) := by
  obtain ⟨hi, _⟩ :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mp hq
  let W := coveredRegion Q.1.1
  let S := W \ triangularBoundary
  let N := W ∩ triangularBoundary
  have hdecomp : W = S ∪ N := by
    ext x
    simp [S, N]
  have hNnull : volume N = 0 := by
    apply measure_mono_null (Set.inter_subset_right)
    exact volume_triangularBoundary
  have hSmeas : MeasurableSet S := by
    exact (measurableSet_planarCoveredRegion Q).diff measurableSet_triangularBoundary
  have hinj := planarCoveredRegion_projection_injOn (T := T) (Q := Q) hi
  have hSArea : rgTorusArea T (rgTorusProjection T '' S) = diagonalArea S :=
    rgTorusArea_projection_eq T S hSmeas hinj
  have hNArea : rgTorusArea T (rgTorusProjection T '' N) = 0 := by
    have hle := rgTorusArea_projection_le T N
    have hdiag : diagonalArea N = 0 := by
      simp [diagonalArea, hNnull]
    rw [hdiag] at hle
    exact le_antisymm hle bot_le
  have himage : rgTorusProjection T '' W =
      (rgTorusProjection T '' S) ∪ (rgTorusProjection T '' N) := by
    rw [hdecomp, Set.image_union]
  have hvolS : volume S = volume W := by
    apply le_antisymm
    · exact measure_mono Set.sdiff_subset
    · calc
        volume W = volume (S ∪ N) := by rw [hdecomp]
        _ ≤ volume S + volume N := measure_union_le _ _
        _ = volume S := by rw [hNnull, add_zero]
  have hdiagS : diagonalArea S = diagonalArea W := by
    simp [diagonalArea, hvolS]
  have hmono : rgTorusArea T (rgTorusProjection T '' S) ≤
      rgTorusArea T (rgTorusProjection T '' W) := by
    apply rgTorusArea_mono T
    exact Set.image_mono Set.sdiff_subset
  have hupper : rgTorusArea T (rgTorusProjection T '' W) ≤
      rgTorusArea T (rgTorusProjection T '' S) := by
    rw [himage]
    calc
      _ ≤ rgTorusArea T (rgTorusProjection T '' S) +
          rgTorusArea T (rgTorusProjection T '' N) :=
        rgTorusArea_union_le T _ _
      _ = rgTorusArea T (rgTorusProjection T '' S) := by rw [hNArea, add_zero]
  have htotal : rgTorusArea T (rgTorusProjection T '' W) = diagonalArea W := by
    calc
      rgTorusArea T (rgTorusProjection T '' W) =
          rgTorusArea T (rgTorusProjection T '' S) := le_antisymm hupper hmono
      _ = diagonalArea S := hSArea
      _ = diagonalArea W := hdiagS
  rw [region_of_projection hq] at *
  simpa [W] using htotal

private theorem rgTorusProjection_triangularBallUnion_eq
    (T : RGTorusShape) (centers : Set DiagonalPoint) (r : ℝ) (hr : 0 < r) :
    rgTorusProjection T '' triangularBallUnion centers r =
      rgTorusBallUnion T (rgTorusProjection T '' centers) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨c, hc, hyc⟩
    have hball := rgTorusBall_eq_projection_image_of_lift
      T (rgTorusProjection T c) c r hr rfl
    apply Set.mem_iUnion₂.mpr
    refine ⟨rgTorusProjection T c, ?_, ?_⟩
    · exact Set.mem_image_of_mem _ hc
    · rw [hball]
      exact ⟨y, hyc, rfl⟩
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    rcases hc with ⟨y, hyc, rfl⟩
    have hball := rgTorusBall_eq_projection_image_of_lift
      T (rgTorusProjection T y) y r hr rfl
    rw [hball] at hxc
    rcases hxc with ⟨z, hzr, hzx⟩
    exact ⟨z, ⟨y, hyc, hzr⟩, hzx⟩

/-- A planar fatness decomposition projects to a quotient fatness
decomposition for every torus shape, including wrapping balls. -/
theorem rgIsFatTorusPattern_of_planarProjection {T : RGTorusShape}
    {P : RGTorusPattern T} {Q : RGPlanarPattern} {ε R : {x : ℝ // 0 < x}}
    (hq : torusFirstStepPlanarPatternProjection T Q = some P)
    (hfat : IsFatSupportPattern ε R Q.1) :
    rgIsFatTorusPattern T P ε R := by
  change rgIsFatTorus T (rgTorusCoveredRegion T P) ε R
  change Q.1.1.Finite ∧ IsFatPattern Q.1 ε R at hfat
  obtain ⟨_, hfat⟩ := hfat
  change IsFat (coveredRegion Q.1.1) ε R at hfat
  obtain ⟨Wf, Wboundary, hdecomp, ⟨centers, hcore⟩, harea⟩ := hfat
  refine ⟨rgTorusProjection T '' Wf,
    rgTorusProjection T '' Wboundary, ?_, ?_, ?_⟩
  · rw [region_of_projection hq, hdecomp, Set.image_union]
  · refine ⟨rgTorusProjection T '' centers, ?_⟩
    rw [hcore]
    exact rgTorusProjection_triangularBallUnion_eq T centers R.1 R.2
  · calc
      rgTorusArea T (rgTorusProjection T '' Wboundary) ≤ diagonalArea Wboundary :=
        rgTorusArea_projection_le T Wboundary
      _ ≤ ENNReal.ofReal ε.1 * diagonalArea (coveredRegion Q.1.1) := harea
      _ = ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) := by
        rw [area_of_projection hq]

end TiltedIsing.Impl.RG
