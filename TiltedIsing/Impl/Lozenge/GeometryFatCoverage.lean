-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatCoverageClosure

/-! # Ball-core boundary layers and missed-vertex counts

The source node `lem:fat-coverage#boundary-layer-count`, the proof of Lemma 5.4 [`lem:fat-coverage`].
The retained squares are the fixed fundamental-cell grid squares contained
in the ball core. Both the exceptional region and the extra tiling-closure
cost are counted in actual honeycomb vertices.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory Metric
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Distinct grid cells have disjoint honeycomb vertex sets. -/
theorem coverageCells_disjoint (L : ℕ+) :
    Pairwise fun p q => Disjoint (cellTriangles L p) (cellTriangles L q) := by
  intro p q hpq
  apply Finset.disjoint_left.mpr
  intro v hvp hvq
  exact hpq (((mem_cellTriangles L p v).mp hvp).symm.trans
    ((mem_cellTriangles L q v).mp hvq))

/-- `lem:fat-coverage#boundary-layer-count`, the proof of Lemma 5.4 [`lem:fat-coverage`].
There is an absolute geometric constant. Retaining the grid squares
contained in the ball core misses at most `C(ε + L/R)|S|` vertices;
the additional tiling-closure boundary cost is at most `C/R * |S|`.
The finite lozenge set need only consist of valid edges, so this includes
every source pattern without imposing any extension-to-a-tiling premise. -/
theorem fatCoverage_boundaryLayerCount :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ+) (T : Finset (HexVertex × HexVertex)),
      (∀ e ∈ T, honeycomb.Adj e.1 e.2) →
      ∀ ε R : {x : ℝ // 0 < x}, C*(L:ℝ) ≤ R.val →
      IsFat (coveredRegion (T : Set _)) ε R →
      ∃ centers : Set GeometryPlane,
        (diagonalEuclidean ⁻¹' ballUnion centers R.val ⊆ coveredRegion (T : Set _)) ∧
        (∀ p ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val),
          cellTriangles L p ⊆ triangleSupport T) ∧
        (∀ p ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val),
          ∀ q ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val), p ≠ q →
          Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
        (((coverageMissed L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val)).card : ℝ) ≤
          C*(ε.val + (L:ℝ)/R.val)*(triangleSupport T).card) ∧
        (((coverageTileBoundary T
            (diagonalEuclidean ⁻¹' ballUnion centers R.val)).card : ℝ) ≤
          C/R.val*(triangleSupport T).card) := by
  refine ⟨1024, by norm_num, ?_⟩
  intro L T hT ε R hLR hfat
  obtain ⟨F,E,hW,⟨D,hF⟩,hE⟩ := hfat
  let centers := diagonalEuclidean '' D
  have hF' : F = diagonalEuclidean ⁻¹' ballUnion centers R.val := by
    rw [hF,preimage_ballUnion]
    congr 1
    exact (Set.preimage_image_eq D diagonalEuclidean_injective).symm
  rw [hF'] at hW
  have hU : diagonalEuclidean ⁻¹' ballUnion centers R.val ⊆ coveredRegion (T : Set _) := by
    rw [hW]
    exact subset_union_left
  have hEvol : volume E ≤ ENNReal.ofReal ε.val * volume (coverageRegion (triangleSupport T)) := by
    rw [coverageRegion_triangleSupport]
    unfold diagonalArea at hE
    rw [mul_left_comm (ENNReal.ofReal ε.val)] at hE
    exact (ENNReal.mul_le_mul_iff_right (by positivity)
      ENNReal.ofReal_ne_top).mp hE
  have hW' : coverageRegion (triangleSupport T) =
      (diagonalEuclidean ⁻¹' ballUnion centers R.val) ∪ E := by
    rw [coverageRegion_triangleSupport]
    exact hW
  have hεpos : 0 < ε.val := ε.property
  have hRpos : 0 < R.val := R.property
  have hLpos : 0 < (L:ℝ) := by exact_mod_cast L.pos
  have hLone : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt L.pos
  have h8LR : 8*(L:ℝ) ≤ R.val := by linarith
  have hR16 : 16 ≤ R.val := by nlinarith
  have hmiss := coverage_count_of_area
    (by positivity : 0 ≤ ε.val + 16*(L:ℝ)/R.val)
    (coverageMissed_area_bound L (triangleSupport T) centers R.property ε.property.le
      h8LR E hW' hEvol)
  have hclose := coverageTileBoundary_count T hT centers hR16 hU
  refine ⟨centers,hU,?_,?_,?_,?_⟩
  · intro p hp
    apply coverageSquare_vertices
    rw [coverageRegion_triangleSupport]
    exact ((Finset.mem_filter.mp hp).2).trans hU
  · intro p _ q _ hpq
    exact coverageCells_disjoint L hpq
  · apply hmiss.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ ((triangleSupport T).card : ℝ))
    have hq : 0 ≤ (L:ℝ)/R.val := by positivity
    calc
      16*(ε.val + 16*(L:ℝ)/R.val) = 16*ε.val + 256*((L:ℝ)/R.val) := by ring
      _ ≤ 1024*(ε.val + (L:ℝ)/R.val) := by nlinarith [ε.property]
  · apply hclose.trans
    gcongr
    norm_num

end
end TiltedIsing.Impl.Lozenge

/-!
## `lem:fat-coverage#boundary-layer-count`

```lean
theorem fatCoverage_boundaryLayerCount :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ+) (T : Finset (HexVertex × HexVertex)),
      (∀ e ∈ T, honeycomb.Adj e.1 e.2) →
      ∀ ε R : {x : ℝ // 0 < x}, C*(L:ℝ) ≤ R.val →
      IsFat (coveredRegion (T : Set _)) ε R →
      ∃ centers : Set GeometryPlane,
        (diagonalEuclidean ⁻¹' ballUnion centers R.val ⊆ coveredRegion (T : Set _)) ∧
        (∀ p ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val),
          cellTriangles L p ⊆ triangleSupport T) ∧
        (∀ p ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val),
          ∀ q ∈ coverageCells L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val), p ≠ q →
          Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
        (((coverageMissed L (triangleSupport T)
            (diagonalEuclidean ⁻¹' ballUnion centers R.val)).card : ℝ) ≤
          C*(ε.val + (L:ℝ)/R.val)*(triangleSupport T).card) ∧
        (((coverageTileBoundary T
            (diagonalEuclidean ⁻¹' ballUnion centers R.val)).card : ℝ) ≤
          C/R.val*(triangleSupport T).card)
```

* Absolute geometric constants: `∃ C : ℝ, 0 < C`; the proof takes 1024.
* Fixed fundamental-cell side L: `L : ℕ+`; `cellTriangles L p` contains
  both honeycomb colors in the L-by-L array of fundamental cells.
* Finite lozenge-pattern support S: `triangleSupport T`. The quantifier
  allows every finite valid-edge set, hence in particular every pattern;
  the geometric proof does not require an extra matching premise.
* Positive ε and R: the two positive-real subtypes.
* R sufficiently large compared with L: `C*(L:ℝ) ≤ R.val`.
* The support is (ε,R)-fat: `IsFat (coveredRegion (T : Set _)) ε R`.
* Source ball core U: `diagonalEuclidean ⁻¹' ballUnion centers R.val`,
  with `centers` obtained from the actual fatness decomposition.
* The core is contained in the support: the first conclusion clause.
* Chosen squares are exactly those in the fixed grid contained in U:
  `coverageCells`; `coverageSquare` is the closed union of their actual
  elementary triangles. The second clause puts all their vertices in S.
* The squares have disjoint vertex sets: the third conclusion clause.
* Missed vertices, including the exceptional support part: the fourth
  clause is the `C(ε + L/R)|S|` bound on `coverageMissed`.
* Additional tiling-closure cost: the last clause bounds by `C/R * |S|`
  every vertex of every pattern tile meeting both U and its complement,
  including boundary-only intersections. This includes all boundary
  tiles from the source's positive-area tiling closure.
* The area-to-vertex conversion is proved: disjoint inset rectangles
  have exact area 1/16; no count/area comparison is assumed.
* Whole-carrier geometric objects: the honeycomb triangles, lozenges,
  grid ownership and Υ-induced triangular metric are imported unchanged.

-/
