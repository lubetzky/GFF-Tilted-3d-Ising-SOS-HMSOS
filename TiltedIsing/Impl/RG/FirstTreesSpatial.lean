-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsGeometry
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Tactic

/-! # Stretched-distance shortcuts for the first-step traversal

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. These lemmas concern the actual Euclidean stretched
edge cost of `anchoredTreeLength`, including field occurrences at the
same lattice site. No supremum/product norm is substituted for Euclidean
length in the spatial weight.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Complex coordinates of a source field occurrence's lattice position. -/
@[expose] def firstTreeOccurrencePosition (x : FieldOccurrence) : ℂ :=
  ⟨(x.2.1 : ℝ),(x.2.2 : ℝ)⟩

/-- The RG edge-cost convention is the Euclidean stretched distance. -/
theorem firstTreeOccurrenceEdgeCost_eq (x y : FieldOccurrence) :
    occurrenceEdgeCost x y =
      Real.sqrt (1+‖firstTreeOccurrencePosition x-firstTreeOccurrencePosition y‖) := by
  simp [occurrenceEdgeCost,firstTreeOccurrencePosition,Complex.norm_def,
    Complex.normSq_apply,Int.cast_sub,pow_two]

/-- The source edge cost is nonnegative, also on equal-position fields. -/
theorem firstTreeOccurrenceEdgeCost_nonneg (x y : FieldOccurrence) :
    0 ≤ occurrenceEdgeCost x y := Real.sqrt_nonneg _

/-- Triangle inequality for the exact stretched Euclidean edge cost. -/
theorem firstTreeOccurrenceEdgeCost_triangle (x y z : FieldOccurrence) :
    occurrenceEdgeCost x z ≤ occurrenceEdgeCost x y+occurrenceEdgeCost y z := by
  simp only [firstTreeOccurrenceEdgeCost_eq]
  have ht := norm_sub_le_norm_sub_add_norm_sub (firstTreeOccurrencePosition x)
    (firstTreeOccurrencePosition y) (firstTreeOccurrencePosition z)
  have h₁ := Real.sq_sqrt (by positivity :
    0 ≤ 1+‖firstTreeOccurrencePosition x-firstTreeOccurrencePosition z‖)
  have h₂ := Real.sq_sqrt (by positivity :
    0 ≤ 1+‖firstTreeOccurrencePosition x-firstTreeOccurrencePosition y‖)
  have h₃ := Real.sq_sqrt (by positivity :
    0 ≤ 1+‖firstTreeOccurrencePosition y-firstTreeOccurrencePosition z‖)
  have h₄ := Real.sqrt_nonneg (1+‖firstTreeOccurrencePosition x-firstTreeOccurrencePosition z‖)
  have h₅ := Real.sqrt_nonneg (1+‖firstTreeOccurrencePosition x-firstTreeOccurrencePosition y‖)
  have h₆ := Real.sqrt_nonneg (1+‖firstTreeOccurrencePosition y-firstTreeOccurrencePosition z‖)
  nlinarith [mul_nonneg h₅ h₆]

/-- Total stretched edge length of a traversal walk through input supports,
contractions and external legs (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]). -/
@[expose] noncomputable def firstTreeWalkCost {G : SimpleGraph FieldOccurrence} :
    {x y : FieldOccurrence} → G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ p => occurrenceEdgeCost x z+firstTreeWalkCost p

/-- Every traversal has nonnegative stretched length. -/
theorem firstTreeWalkCost_nonneg {G : SimpleGraph FieldOccurrence}
    {x y : FieldOccurrence} (p : G.Walk x y) : 0 ≤ firstTreeWalkCost p := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih => exact add_nonneg (firstTreeOccurrenceEdgeCost_nonneg _ _) ih

/-- Shortcutting a traversal between different external occurrences cannot
increase its stretched edge cost. A trivial walk is excluded by `x ≠ y`;
the source edge cost itself is one on the diagonal. -/
theorem firstTreeOccurrenceEdgeCost_le_walk {G : SimpleGraph FieldOccurrence}
    {x y : FieldOccurrence} (p : G.Walk x y) (hne : x ≠ y) :
    occurrenceEdgeCost x y ≤ firstTreeWalkCost p := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons x z y h p ih =>
    change occurrenceEdgeCost x y ≤ occurrenceEdgeCost x z+firstTreeWalkCost p
    by_cases hz : z = y
    · subst y
      exact le_add_of_nonneg_right (firstTreeWalkCost_nonneg p)
    · exact (firstTreeOccurrenceEdgeCost_triangle x z y).trans
        (add_le_add le_rfl (ih hz))

/-- The positive spatial weight of a shortcut is paid for by the product
of the traversal edge weights, represented as the exponential total cost. -/
theorem firstTreeSpatialWeight_le_walk {G : SimpleGraph FieldOccurrence}
    {x y : FieldOccurrence} (p : G.Walk x y) (hne : x ≠ y) (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (a*occurrenceEdgeCost x y) ≤ Real.exp (a*firstTreeWalkCost p) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (firstTreeOccurrenceEdgeCost_le_walk p hne) ha)

end TiltedIsing.Impl.RG
