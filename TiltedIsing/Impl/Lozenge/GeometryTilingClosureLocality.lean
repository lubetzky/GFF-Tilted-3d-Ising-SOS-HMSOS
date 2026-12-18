-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedLocalityActivity
import Mathlib.Analysis.Convex.Measure

/-!
# The ambient tiling in a closure containment test

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: a ball core contained in the geometric region of a
common pattern has the same positive-area closure in either reference.
The elementary triangle boundary lines have zero area.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open MeasureTheory Set
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Boundary lines of the triangular lattice, §2 [`sec:tetris`]. -/
def triangularBoundary : Set DiagonalPoint :=
  {x | ∃ m : ℤ, x.1 = m ∨ x.2 = m ∨ x.2 = x.1 - m}

theorem volume_triangularBoundary : volume triangularBoundary = 0 := by
  have hvertical (m : ℤ) : volume {x : DiagonalPoint | x.1 = m} = 0 := by
    have he : {x : DiagonalPoint | x.1 = m} = ({(m : ℝ)} : Set ℝ) ×ˢ univ := by
      ext x; simp
    rw [he, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hhorizontal (m : ℤ) : volume {x : DiagonalPoint | x.2 = m} = 0 := by
    have he : {x : DiagonalPoint | x.2 = m} = (univ : Set ℝ) ×ˢ {(m : ℝ)} := by
      ext x; simp
    rw [he, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hdiagonal (m : ℤ) : volume {x : DiagonalPoint | x.2 = x.1 - m} = 0 := by
    have hm : MeasurableSet {x : DiagonalPoint | x.2 = x.1 - m} :=
      (isClosed_eq continuous_snd (continuous_fst.sub continuous_const)).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have hf (x : ℝ) : (fun y : ℝ => (x, y)) ⁻¹' {z : DiagonalPoint | z.2 = z.1 - m} =
        {x - (m : ℝ)} := by ext y; simp
    simp [hf]
  have he : triangularBoundary = ⋃ m : ℤ,
      ({x : DiagonalPoint | x.1 = m} ∪ {x | x.2 = m} ∪ {x | x.2 = x.1 - m}) := by
    ext x; simp [triangularBoundary, or_assoc]
  rw [he]
  apply measure_iUnion_null
  intro m
  exact measure_union_null (measure_union_null (hvertical m) (hhorizontal m)) (hdiagonal m)

/-- Away from their sides, the elementary triangles are unique. -/
theorem triangleRegion_unique_off_boundary {v w : HexVertex} {x : DiagonalPoint}
    (hv : x ∈ triangleRegion v) (hw : x ∈ triangleRegion w)
    (hx : x ∉ triangularBoundary) : v = w := by
  have hv' := (mem_triangleRegion_iff v x).mp hv
  have hw' := (mem_triangleRegion_iff w x).mp hw
  have hneq1 (m : ℤ) : x.1 ≠ m := fun hm => hx ⟨m, Or.inl hm⟩
  have hneq2 (m : ℤ) : x.2 ≠ m := fun hm => hx ⟨m, Or.inr (Or.inl hm)⟩
  have hlt1v : x.1 < (v.1.1 : ℝ) + 1 := lt_of_le_of_ne hv'.2.1
    (by simpa only [Int.cast_add, Int.cast_one] using hneq1 (v.1.1 + 1))
  have hlt1w : x.1 < (w.1.1 : ℝ) + 1 := lt_of_le_of_ne hw'.2.1
    (by simpa only [Int.cast_add, Int.cast_one] using hneq1 (w.1.1 + 1))
  have hlt2v : x.2 < (v.1.2 : ℝ) + 1 := lt_of_le_of_ne hv'.2.2.2.1
    (by simpa only [Int.cast_add, Int.cast_one] using hneq2 (v.1.2 + 1))
  have hlt2w : x.2 < (w.1.2 : ℝ) + 1 := lt_of_le_of_ne hw'.2.2.2.1
    (by simpa only [Int.cast_add, Int.cast_one] using hneq2 (w.1.2 + 1))
  have hp1 : v.1.1 = w.1.1 := by
    have h1 : (v.1.1 : ℝ) < w.1.1 + 1 := hv'.1.trans_lt hlt1w
    have h2 : (w.1.1 : ℝ) < v.1.1 + 1 := hw'.1.trans_lt hlt1v
    have h1' : v.1.1 < w.1.1 + 1 := by exact_mod_cast h1
    have h2' : w.1.1 < v.1.1 + 1 := by exact_mod_cast h2
    omega
  have hp2 : v.1.2 = w.1.2 := by
    have h1 : (v.1.2 : ℝ) < w.1.2 + 1 := hv'.2.2.1.trans_lt hlt2w
    have h2 : (w.1.2 : ℝ) < v.1.2 + 1 := hw'.2.2.1.trans_lt hlt2v
    have h1' : v.1.2 < w.1.2 + 1 := by exact_mod_cast h1
    have h2' : w.1.2 < v.1.2 + 1 := by exact_mod_cast h2
    omega
  have hb : v.2 = w.2 := by
    by_contra hn
    have hd : x.2 = x.1 - ((v.1.1 - v.1.2 : ℤ) : ℝ) := by
      have hvd := hv'.2.2.2.2
      have hwd := hw'.2.2.2.2
      rw [← hp1, ← hp2] at hwd
      cases hvb : v.2 <;> cases hwb : w.2 <;> simp_all <;> push_cast <;> linarith
    exact hx ⟨v.1.1 - v.1.2, Or.inr (Or.inr hd)⟩
  exact Prod.ext (Prod.ext hp1 hp2) hb

/-- Distinct triangles intersect in a null set. -/
theorem volume_triangleRegion_inter_eq_zero {v w : HexVertex} (hvw : v ≠ w) :
    volume (triangleRegion v ∩ triangleRegion w) = 0 := by
  apply measure_mono_null _ volume_triangularBoundary
  intro x hx
  by_contra hn
  exact hvw (triangleRegion_unique_off_boundary hx.1 hx.2 hn)

end
end TiltedIsing.Impl.Lozenge
