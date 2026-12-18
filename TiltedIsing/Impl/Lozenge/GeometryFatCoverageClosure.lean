-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatCoverageMeasure

/-! # The additional tiling-closure cost

See the proof of Lemma 5.4 [`lem:fat-coverage`]. A tile crossing the boundary of the ball core has
both of its elementary triangles in a fixed-width two-sided layer.
This proves the extra vertex cost explicitly, with no area/count premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory Metric
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Vertices of tiles intersecting both the core and its complement.
This includes all tiles contributing to the tiling-closure boundary cost
of the proof of Lemma 5.4 [`lem:fat-coverage`], even if the intersection is only on a tile boundary. -/
def coverageTileBoundary (T : Finset (HexVertex × HexVertex)) (U : Set DiagonalPoint) :
    Finset HexVertex :=
  triangleSupport (T.filter fun e =>
    (lozengeRegion e ∩ U).Nonempty ∧ ¬ lozengeRegion e ⊆ U)

/-- Insets of all boundary-tile vertices lie in the two-sided width-eight layer. -/
theorem coverageTileBoundary_inset (T : Finset (HexVertex × HexVertex))
    (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2) (centers : Set GeometryPlane) (R : ℝ)
    {v : HexVertex} (hv : v ∈ coverageTileBoundary T (diagonalEuclidean ⁻¹' ballUnion centers R)) :
    coverageInset v ⊆ diagonalEuclidean ⁻¹'
      (thickening 8 (ballUnion centers R) \ innerCore (ballUnion centers R) 8) := by
  intro x hx
  obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨heT,⟨y,hy,hyU⟩,heout⟩ := Finset.mem_filter.mp he
  have hxloz : x ∈ lozengeRegion e := by
    rcases Finset.mem_insert.mp hve with he | he
    · exact Or.inl (he ▸ coverageInset_subset v hx)
    · have he' : v = e.2 := Finset.mem_singleton.mp he
      exact Or.inr (he' ▸ coverageInset_subset v hx)
  obtain ⟨z,hz,hzU⟩ := Set.not_subset.mp heout
  refine ⟨mem_thickening_iff.mpr ⟨diagonalEuclidean y,hyU,
    lozengeRegion_dist_lt_eight (hT e heT) hxloz hy⟩, ?_⟩
  intro hcore
  have hzUc : diagonalEuclidean z ∈ (ballUnion centers R)ᶜ := hzU
  have hinf := infEDist_le_edist_of_mem (x := diagonalEuclidean x) hzUc
  have hlt : infEDist (diagonalEuclidean x) (ballUnion centers R)ᶜ < ENNReal.ofReal 8 := by
    apply lt_of_le_of_lt hinf
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (lozengeRegion_dist_lt_eight (hT e heT) hxloz hz)
  exact (not_lt_of_ge hcore.2) hlt

/-- The covered lozenges and their triangle support define the same planar region. -/
theorem coverageRegion_triangleSupport (T : Finset (HexVertex × HexVertex)) :
    coverageRegion (triangleSupport T) = coveredRegion (T : Set _) := by
  ext x
  simp only [coverageRegion, triangleSupport, coveredRegion, lozengeRegion,
    Set.mem_iUnion, Set.mem_union, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe]
  constructor
  · rintro ⟨v,⟨e,he,hv⟩,hx⟩
    refine ⟨e,he,?_⟩
    rcases hv with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro ⟨e,he,hx | hx⟩
    · exact ⟨e.1,⟨e,he,Or.inl rfl⟩,hx⟩
    · exact ⟨e.2,⟨e,he,Or.inr rfl⟩,hx⟩

/-- The additional tiling-closure boundary cost is at most `640/R` of
the support vertex count (the proof of Lemma 5.4 [`lem:fat-coverage`]). -/
theorem coverageTileBoundary_count (T : Finset (HexVertex × HexVertex))
    (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2) (centers : Set GeometryPlane)
    {R : ℝ} (hR : 16 ≤ R)
    (hU : diagonalEuclidean ⁻¹' ballUnion centers R ⊆ coveredRegion (T : Set _)) :
    ((coverageTileBoundary T (diagonalEuclidean ⁻¹' ballUnion centers R)).card : ℝ) ≤
      (640/R) * (triangleSupport T).card := by
  have hRp : 0 < R := by linarith
  have hcount := coverageInset_count
    (coverageTileBoundary T (diagonalEuclidean ⁻¹' ballUnion centers R))
    (diagonalEuclidean ⁻¹'
      (thickening 8 (ballUnion centers R) \ innerCore (ballUnion centers R) 8))
    (fun _ hv => coverageTileBoundary_inset T hT centers R hv)
  have harea : ENNReal.ofReal (1/16) *
      (coverageTileBoundary T (diagonalEuclidean ⁻¹' ballUnion centers R)).card ≤
        ENNReal.ofReal (40/R) * volume (coverageRegion (triangleSupport T)) := by
    calc
      _ ≤ _ := hcount
      _ ≤ ENNReal.ofReal (5*8/R) *
          volume (diagonalEuclidean ⁻¹' ballUnion centers R) :=
        coverage_twoSided_boundary centers hRp (by norm_num) (by linarith)
      _ ≤ _ := by
        rw [coverageRegion_triangleSupport]
        gcongr
        norm_num
  have hh := coverage_count_of_area (by positivity : 0 ≤ 40/R) harea
  convert hh using 1 <;> ring

end
end TiltedIsing.Impl.Lozenge
