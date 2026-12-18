-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSpatialExternal
public import TiltedIsing.Impl.RG.BulkFirstStepTaylorEvaluation
import Mathlib.Tactic

/-! # Spatial external-word estimates retaining source locations

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Source endpoints already belong to the input traversal.
They remain in the support when the external convolution legs are
attached, including when there are no remaining fermion fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Attaching external legs also covers every marked source endpoint
in the input traversal, without any additional geometric charge. -/
theorem firstBulkMarkedAssignment_length {t : ℕ}
    (p : FirstTreeTraversalPlan) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ p.support) (centre endpoint : Fin t → FieldOccurrence)
    (hc : ∀ i, centre i ∈ p.support) :
    anchoredTreeLength (marks ∪ Finset.univ.image endpoint) ≤
      2*(p.cost+∑ i, occurrenceEdgeCost (centre i) (endpoint i)) := by
  obtain ⟨q,hq,hcost⟩ := firstTreeAttachExternal_exists p Finset.univ centre endpoint
    (fun i _ => hc i)
  by_cases h : (marks ∪ Finset.univ.image endpoint).Nonempty
  · rw [← hcost]
    apply firstTreeAnchoredLength_le_twice_tree q _ h
    rw [hq]
    exact Finset.union_subset_union hm le_rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,firstTreeAnchoredLength_empty,← hcost]
    have hn := firstTreeRouteCost_nonneg q.route
    rw [q.route_cost] at hn
    linarith

/-- The source-location weight factors into the same internal reserve
and weighted convolution legs as the unmarked estimate. -/
theorem firstBulkMarkedAssignment_weight {d t : ℕ}
    (p : FirstTreeTraversalPlan) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ p.support) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (hc : ∀ i, centre i ∈ p.support)
    (a : ℝ) (ha : 0 ≤ a) (f : Fin t → Fin (2*d)) :
    Real.exp (a*anchoredTreeLength (marks ∪ (Finset.univ.image f).image output)) ≤
      Real.exp (2*a*p.cost)*
        ∏ i, Real.exp (2*a*occurrenceEdgeCost (centre i) (output (f i))) := by
  rw [Finset.image_image]
  have h := firstBulkMarkedAssignment_length p marks hm centre (output ∘ f) hc
  calc
    _ ≤ Real.exp (a*(2*(p.cost+∑ i, occurrenceEdgeCost (centre i) (output (f i))))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)
    _ = _ := by
      rw [← Real.exp_sum,← Real.exp_add,← Finset.mul_sum]
      congr 1
      ring

/-- If the root is a remaining external field, the marked-source
spatial estimate keeps the actual convolution value at that root. -/
theorem firstBulkMarkedExternalWord_output_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (root : Fin (2*d))
    (p : FirstTreeTraversalPlan) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ p.support) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (hc : ∀ i, centre i ∈ p.support)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) ≤
      Real.exp (2*a*p.cost)*
        ∑ i : Fin t, (‖e i root‖ *
          Real.exp (2*a*occurrenceEdgeCost (centre i) (output root))) *
          ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ *
            Real.exp (2*a*occurrenceEdgeCost (centre j) (output y)) := by
  exact firstTreeExternalWord_rooted_bound e root
    (fun U => Real.exp (a*anchoredTreeLength (marks ∪ U.image output)))
    (fun _ => (Real.exp_pos _).le)
    (fun i y => Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)))
    (fun _ _ => (Real.exp_pos _).le) (Real.exp (2*a*p.cost)) (Real.exp_pos _).le
    (firstBulkMarkedAssignment_weight p marks hm centre output hc a ha)

/-- For an input-source root every external leg may be summed. This
estimate includes the empty external word and all pure-source terms. -/
theorem firstBulkMarkedExternalWord_input_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d)
    (p : FirstTreeTraversalPlan) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ p.support) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (hc : ∀ i, centre i ∈ p.support)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ U, ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ *
      Real.exp (a*anchoredTreeLength (marks ∪ U.image output))) ≤
      Real.exp (2*a*p.cost) * ∏ i : Fin t, ∑ y, ‖e i y‖ *
        Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)) := by
  exact firstTreeExternalWord_product_bound e
    (fun U => Real.exp (a*anchoredTreeLength (marks ∪ U.image output)))
    (fun _ => (Real.exp_pos _).le)
    (fun i y => Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)))
    (Real.exp (2*a*p.cost))
    (firstBulkMarkedAssignment_weight p marks hm centre output hc a ha)

end TiltedIsing.Impl.RG
