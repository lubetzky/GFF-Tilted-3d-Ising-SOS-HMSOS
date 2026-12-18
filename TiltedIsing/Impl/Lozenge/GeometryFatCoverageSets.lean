-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatness
public import TiltedIsing.Impl.Lozenge.GeometryGrid

/-! # Fixed-area insets and interior coverage squares

The area-to-vertex conversion invoked in the proof of Lemma 5.4 [`lem:fat-coverage`] is made explicit
by pairwise disjoint positive-area rectangles in the actual honeycomb
triangles. Grid cells use the already proved `cellTriangles` carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set MeasureTheory Metric
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A separated rectangle inside either color of elementary triangle
(the proof of Lemma 5.4 [`lem:fat-coverage`]). Its area in t-coordinates is exactly 1/16. -/
def coverageInset (v : HexVertex) : Set DiagonalPoint :=
  Icc ((v.1.1 : ℝ) + if v.2 then 5/8 else 1/8)
      ((v.1.1 : ℝ) + if v.2 then 7/8 else 3/8) ×ˢ
    Icc ((v.1.2 : ℝ) + if v.2 then 1/8 else 5/8)
      ((v.1.2 : ℝ) + if v.2 then 3/8 else 7/8)

/-- The inset lies strictly inside its owning triangle. -/
theorem coverageInset_subset (v : HexVertex) : coverageInset v ⊆ triangleRegion v := by
  rintro x ⟨hx,hy⟩
  apply (mem_triangleRegion_iff _ _).mpr
  rcases v with ⟨p,b⟩
  cases b <;> simp only [coverageInset, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢ <;>
    constructor
  all_goals first | linarith [hx.1,hx.2,hy.1,hy.2] | constructor
  all_goals first | linarith [hx.1,hx.2,hy.1,hy.2] | constructor
  all_goals first | linarith [hx.1,hx.2,hy.1,hy.2] | constructor
  all_goals linarith [hx.1,hx.2,hy.1,hy.2]

/-- The fixed inset area used to count vertices. -/
theorem volume_coverageInset (v : HexVertex) :
    volume (coverageInset v) = ENNReal.ofReal (1/16) := by
  unfold coverageInset
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hx : ((v.1.1 : ℝ) + (if v.2 then 7/8 else 3/8)) -
      ((v.1.1 : ℝ) + if v.2 then 5/8 else 1/8) = 1/4 := by cases v.2 <;> norm_num <;> ring
  have hy : ((v.1.2 : ℝ) + (if v.2 then 3/8 else 7/8)) -
      ((v.1.2 : ℝ) + if v.2 then 1/8 else 5/8) = 1/4 := by cases v.2 <;> norm_num <;> ring
  rw [hx,hy,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
  norm_num

/-- Insets are measurable rectangles. -/
theorem measurableSet_coverageInset (v : HexVertex) : MeasurableSet (coverageInset v) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- A point in an inset belongs to only its owning elementary triangle.
This also identifies full grid squares contained in a finite support. -/
theorem coverageInset_unique {v w : HexVertex} {x : DiagonalPoint}
    (hx : x ∈ coverageInset v) (hw : x ∈ triangleRegion w) : v = w := by
  have hv₁ : (v.1.1 : ℝ) < x.1 ∧ x.1 < (v.1.1 : ℝ) + 1 := by
    rcases hx with ⟨h₁,h₂⟩
    cases hb : v.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ <;>
      constructor <;> linarith [h₁.1,h₁.2]
  have hv₂ : (v.1.2 : ℝ) < x.2 ∧ x.2 < (v.1.2 : ℝ) + 1 := by
    rcases hx with ⟨h₁,h₂⟩
    cases hb : v.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ <;>
      constructor <;> linarith [h₂.1,h₂.2]
  have hwbox := triangleRegion_subset_square w hw
  have hp : v.1 = w.1 := by
    have h₁ : v.1.1 = w.1.1 := by
      have hlo : (w.1.1 : ℝ) < v.1.1 + 1 := lt_of_le_of_lt hwbox.1.1 hv₁.2
      have hhi : (v.1.1 : ℝ) < w.1.1 + 1 := lt_of_lt_of_le hv₁.1 hwbox.2.1
      have hlo' : w.1.1 < v.1.1 + 1 := by exact_mod_cast hlo
      have hhi' : v.1.1 < w.1.1 + 1 := by exact_mod_cast hhi
      omega
    have h₂ : v.1.2 = w.1.2 := by
      have hlo : (w.1.2 : ℝ) < v.1.2 + 1 := lt_of_le_of_lt hwbox.1.2 hv₂.2
      have hhi : (v.1.2 : ℝ) < w.1.2 + 1 := lt_of_lt_of_le hv₂.1 hwbox.2.2
      have hlo' : w.1.2 < v.1.2 + 1 := by exact_mod_cast hlo
      have hhi' : v.1.2 < w.1.2 + 1 := by exact_mod_cast hhi
      omega
    exact Prod.ext h₁ h₂
  apply Prod.ext hp
  have htri := (mem_triangleRegion_iff w x).mp hw
  rcases hx with ⟨hx,hy⟩
  rcases v with ⟨p,b⟩
  rcases w with ⟨q,c⟩
  dsimp only at hp
  subst q
  cases b <;> cases c <;> simp_all only [coverageInset, Bool.false_eq_true, ↓reduceIte]
  all_goals linarith [hx.1,hx.2,hy.1,hy.2,htri.2.2.2.2]

/-- Different triangle insets are disjoint, so their areas add exactly. -/
theorem coverageInset_disjoint : Pairwise fun v w => Disjoint (coverageInset v) (coverageInset w) := by
  intro v w hvw
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hvw (coverageInset_unique hx (coverageInset_subset w hy))

/-- Area-to-vertex conversion for any region containing these insets. -/
theorem coverageInset_count (V : Finset HexVertex) (E : Set DiagonalPoint)
    (hE : ∀ v ∈ V, coverageInset v ⊆ E) :
    ENNReal.ofReal (1/16) * V.card ≤ volume E := by
  calc
    _ = ∑ v ∈ V, volume (coverageInset v) := by simp [volume_coverageInset, mul_comm]
    _ = volume (⋃ v ∈ V, coverageInset v) := by
      symm
      exact measure_biUnion_finset (fun _ _ _ _ hne => coverageInset_disjoint hne)
        (fun _ _ => measurableSet_coverageInset _)
    _ ≤ _ := measure_mono (by
      intro x hx
      obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
      exact hE v hv hx)

/-- Region covered by a finite set of honeycomb triangles (the proof of Lemma 5.4 [`lem:fat-coverage`]). -/
def coverageRegion (S : Finset HexVertex) : Set DiagonalPoint :=
  ⋃ v ∈ S, triangleRegion v

/-- The geometric square associated to an existing side-L grid cell. -/
def coverageSquare (L : ℕ+) (p : HexCoord) : Set DiagonalPoint :=
  coverageRegion (cellTriangles L p)

/-- Select precisely the grid squares contained in the radius-R ball core,
as prescribed by the proof of Lemma 5.4 [`lem:fat-coverage`]. -/
def coverageCells (L : ℕ+) (S : Finset HexVertex) (U : Set DiagonalPoint) : Finset HexCoord :=
  (supportCells L S).filter fun p => coverageSquare L p ⊆ U

/-- Vertices missed by the selected squares. -/
def coverageMissed (L : ℕ+) (S : Finset HexVertex) (U : Set DiagonalPoint) : Finset HexVertex :=
  S \ (coverageCells L S U).biUnion (cellTriangles L)

/-- Every missed vertex has a point of its grid square outside the core. -/
theorem coverageMissed_outside {L : ℕ+} {S : Finset HexVertex} {U : Set DiagonalPoint}
    {v : HexVertex} (hv : v ∈ coverageMissed L S U) :
    ∃ w ∈ cellTriangles L (supportCell L v), ∃ y ∈ triangleRegion w, y ∉ U := by
  have hbad : ¬ coverageSquare L (supportCell L v) ⊆ U := by
    intro hsub
    apply (Finset.mem_sdiff.mp hv).2
    apply Finset.mem_biUnion.mpr
    refine ⟨supportCell L v, ?_, (mem_cellTriangles L _ v).mpr rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨v,(Finset.mem_sdiff.mp hv).1,rfl⟩,hsub⟩
  obtain ⟨y,hy,hyU⟩ := Set.not_subset.mp hbad
  obtain ⟨w,hw,hyw⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨w,hw,y,hyw,hyU⟩

end
end TiltedIsing.Impl.Lozenge
