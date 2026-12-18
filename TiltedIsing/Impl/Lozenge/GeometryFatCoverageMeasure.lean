-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatCoverageSets

/-! # Counting the missed triangles of a fat support

See the proof of Lemma 5.4 [`lem:fat-coverage`]: a missed triangle's inset is in the exceptional region
or within `8L` of the complement of the ball core. All area comparisons
are transferred through the diagonal chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory Metric
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite triangle support has coordinate area at most its vertex count. -/
theorem volume_coverageRegion_le (S : Finset HexVertex) :
    volume (coverageRegion S) ≤ S.card := by
  calc
    _ ≤ ∑ v ∈ S, volume (triangleRegion v) := measure_biUnion_finset_le S _
    _ ≤ ∑ _v ∈ S, (1 : ENNReal) :=
      Finset.sum_le_sum fun v _ => volume_triangleRegion_le_one v
    _ = _ := by simp

/-- Transfer the inner ball boundary estimate to the existing t-chart. -/
theorem coverage_inner_boundary (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R) :
    volume (diagonalEuclidean ⁻¹' (ballUnion centers R \ innerCore (ballUnion centers R) t)) ≤
      ENNReal.ofReal (2*t/R) * volume (diagonalEuclidean ⁻¹' ballUnion centers R) := by
  apply volume_le_of_diagonalEuclidean_image_le
  simpa only [Set.image_preimage_eq _ diagonalEuclidean_surjective] using
    ballUnion_inner_boundary centers hR ht htR

/-- Transfer the two-sided ball boundary estimate to the existing t-chart. -/
theorem coverage_twoSided_boundary (centers : Set GeometryPlane) {R t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t ≤ R/2) :
    volume (diagonalEuclidean ⁻¹'
      (thickening t (ballUnion centers R) \ innerCore (ballUnion centers R) t)) ≤
      ENNReal.ofReal (5*t/R) * volume (diagonalEuclidean ⁻¹' ballUnion centers R) := by
  apply volume_le_of_diagonalEuclidean_image_le
  simpa only [Set.image_preimage_eq _ diagonalEuclidean_surjective] using
    ballUnion_twoSided_boundary centers hR ht htR

/-- The inset of a missed vertex lies in the exceptional support region
or in the core's inner `8L` boundary layer. -/
theorem coverageMissed_inset_subset (L : ℕ+) (S : Finset HexVertex)
    (centers : Set GeometryPlane) (R : ℝ) {E : Set DiagonalPoint}
    (hW : coverageRegion S = (diagonalEuclidean ⁻¹' ballUnion centers R) ∪ E)
    {v : HexVertex} (hv : v ∈ coverageMissed L S (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    coverageInset v ⊆ E ∪ diagonalEuclidean ⁻¹'
      (ballUnion centers R \ innerCore (ballUnion centers R) (8*(L:ℝ))) := by
  intro x hx
  by_cases hxU : diagonalEuclidean x ∈ ballUnion centers R
  · right
    refine ⟨hxU, ?_⟩
    intro hcore
    obtain ⟨w,hw,y,hy,hyU⟩ := coverageMissed_outside hv
    have hp : supportCell L w = supportCell L v := (mem_cellTriangles L _ w).mp hw
    have hxD := supportCellCenter_triangle_dist_lt L v (coverageInset_subset v hx)
    have hyD := supportCellCenter_triangle_dist_lt L w hy
    rw [hp] at hyD
    have hdist : dist (diagonalEuclidean x) (diagonalEuclidean y) < 8*(L:ℝ) := by
      have htri := dist_triangle (diagonalEuclidean x)
        (diagonalEuclidean (supportCellCenter L (supportCell L v))) (diagonalEuclidean y)
      rw [dist_comm (diagonalEuclidean x)
        (diagonalEuclidean (supportCellCenter L (supportCell L v)))] at htri
      linarith
    have hyUc : diagonalEuclidean y ∈ (ballUnion centers R)ᶜ := hyU
    have hinf := infEDist_le_edist_of_mem (x := diagonalEuclidean x) hyUc
    have hlt : infEDist (diagonalEuclidean x) (ballUnion centers R)ᶜ <
        ENNReal.ofReal (8*(L:ℝ)) := by
      apply lt_of_le_of_lt hinf
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdist
    exact (not_lt_of_ge hcore.2) hlt
  · left
    have hxW : x ∈ coverageRegion S :=
      Set.mem_iUnion₂.mpr ⟨v,(Finset.mem_sdiff.mp hv).1,coverageInset_subset v hx⟩
    rw [hW] at hxW
    exact hxW.resolve_left hxU

/-- The source missed-vertex estimate before replacing support area by cardinality. -/
theorem coverageMissed_area_bound (L : ℕ+) (S : Finset HexVertex)
    (centers : Set GeometryPlane) {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hLR : 8*(L:ℝ) ≤ R) (E : Set DiagonalPoint)
    (hW : coverageRegion S = (diagonalEuclidean ⁻¹' ballUnion centers R) ∪ E)
    (hE : volume E ≤ ENNReal.ofReal ε * volume (coverageRegion S)) :
    ENNReal.ofReal (1/16) *
        (coverageMissed L S (diagonalEuclidean ⁻¹' ballUnion centers R)).card ≤
      ENNReal.ofReal (ε + 16*(L:ℝ)/R) * volume (coverageRegion S) := by
  have hU : diagonalEuclidean ⁻¹' ballUnion centers R ⊆ coverageRegion S := by
    rw [hW]
    exact subset_union_left
  calc
    _ ≤ volume (E ∪ diagonalEuclidean ⁻¹'
        (ballUnion centers R \ innerCore (ballUnion centers R) (8*(L:ℝ)))) :=
      coverageInset_count _ _ (fun _ hv => coverageMissed_inset_subset L S centers R hW hv)
    _ ≤ volume E + volume (diagonalEuclidean ⁻¹'
        (ballUnion centers R \ innerCore (ballUnion centers R) (8*(L:ℝ)))) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε * volume (coverageRegion S) +
        ENNReal.ofReal (2*(8*(L:ℝ))/R) *
          volume (diagonalEuclidean ⁻¹' ballUnion centers R) :=
      add_le_add hE (coverage_inner_boundary centers hR (by positivity) hLR)
    _ ≤ ENNReal.ofReal ε * volume (coverageRegion S) +
        ENNReal.ofReal (2*(8*(L:ℝ))/R) * volume (coverageRegion S) := by
      gcongr
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add hε (by positivity)]
      congr 2
      ring

/-- Convert an inset-area estimate into a real vertex bound, without
assuming exact area one for lattice cells. -/
theorem coverage_count_of_area {V S : Finset HexVertex} {a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal (1/16) * V.card ≤ ENNReal.ofReal a * volume (coverageRegion S)) :
    (V.card : ℝ) ≤ 16*a*S.card := by
  have h' : ENNReal.ofReal (1/16) * V.card ≤ ENNReal.ofReal a * S.card :=
    h.trans (mul_le_mul' le_rfl (volume_coverageRegion_le S))
  have hr := ENNReal.toReal_mono (by finiteness) h'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/16),
    ENNReal.toReal_ofReal ha, ENNReal.toReal_natCast] at hr
  linarith

/-- A full grid square contained in the support has all its honeycomb vertices there. -/
theorem coverageSquare_vertices {L : ℕ+} {p : HexCoord} {S : Finset HexVertex}
    (h : coverageSquare L p ⊆ coverageRegion S) : cellTriangles L p ⊆ S := by
  intro v hv
  let x : DiagonalPoint :=
    ((v.1.1 : ℝ) + if v.2 then 3/4 else 1/4,
      (v.1.2 : ℝ) + if v.2 then 1/4 else 3/4)
  have hx : x ∈ coverageInset v := by
    cases hb : v.2 <;> simp [coverageInset,x,hb] <;> constructor <;> norm_num
  have hxS := h (Set.mem_iUnion₂.mpr ⟨v,hv,coverageInset_subset v hx⟩)
  obtain ⟨w,hw,hxw⟩ := Set.mem_iUnion₂.mp hxS
  rwa [coverageInset_unique hx hxw]

end
end TiltedIsing.Impl.Lozenge
