-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPlanAttach
public import TiltedIsing.Impl.RG.FirstTreesExternalRoot
import Mathlib.Tactic

/-! # Spatially weighted output-rooted external words

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Attach the actual external convolution endpoints to
the support/contraction traversal before estimating exterior coefficients.
The marked leg retains its value at the prescribed output root.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- No spanning tree exists on the empty external support; the source
length convention is consequently zero. -/
theorem firstTreeAnchoredLength_empty : anchoredTreeLength ∅ = 0 := by
  have h : {r : ℝ | ∃ T : SimpleGraph {x : FieldOccurrence // x ∈ (∅ : Finset _)},
      T.IsTree ∧ r = supportTreeCost ∅ T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨T,hT,_⟩
    let x : {x : FieldOccurrence // x ∈ (∅ : Finset FieldOccurrence)} :=
      Classical.choice hT.connected.nonempty
    exact Finset.notMem_empty x.val x.property
  rw [anchoredTreeLength,h,Real.sInf_empty]

/-- Attaching any finite family of convolution legs charges each leg
once, even if several endpoints or input anchors coincide. -/
theorem firstTreeAttachExternal_exists {I : Type*} [DecidableEq I]
    (p : FirstTreeTraversalPlan) (U : Finset I) (centre endpoint : I → FieldOccurrence)
    (hcentre : ∀ i ∈ U, centre i ∈ p.support) :
    ∃ q : FirstTreeTraversalPlan,
      q.support = p.support ∪ U.image endpoint ∧
      q.cost = p.cost + ∑ i ∈ U, occurrenceEdgeCost (centre i) (endpoint i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨p, by simp, by simp⟩
  | @insert i U hi ih =>
    obtain ⟨q,hq,hcost⟩ := ih (fun j hj => hcentre j (Finset.mem_insert_of_mem hj))
    have hc : centre i ∈ q.support := by
      rw [hq]
      exact Finset.mem_union_left _ (hcentre i (Finset.mem_insert_self _ _))
    refine ⟨q.attach (centre i) (.point (endpoint i)), ?_, ?_⟩
    · rw [FirstTreeTraversalPlan.attach_support,hq]
      ext x
      simp only [FirstTreeTraversalPlan.support,Finset.mem_union,Finset.mem_singleton,
        Finset.image_insert,Finset.mem_insert]
      tauto
    · rw [FirstTreeTraversalPlan.attach_cost _ _ _ hc,hcost,Finset.sum_insert hi]
      simp only [FirstTreeTraversalPlan.cost,FirstTreeTraversalPlan.root]
      ring

/-- Doubling the traversal pays the actual external spanning-tree
minimum, without requiring distinct external endpoints. -/
theorem firstTreeExternalAssignment_length {t : ℕ}
    (p : FirstTreeTraversalPlan) (centre endpoint : Fin t → FieldOccurrence)
    (hcentre : ∀ i, centre i ∈ p.support) :
    anchoredTreeLength (Finset.univ.image endpoint) ≤
      2*(p.cost + ∑ i, occurrenceEdgeCost (centre i) (endpoint i)) := by
  obtain ⟨q,hq,hcost⟩ := firstTreeAttachExternal_exists p Finset.univ centre endpoint
    (fun i _ => hcentre i)
  by_cases h : (Finset.univ.image endpoint).Nonempty
  · rw [← hcost]
    exact firstTreeAnchoredLength_le_twice_tree q _ h (by rw [hq]; exact Finset.subset_union_right)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty]
    have hqnonneg : 0 ≤ q.cost := by
      have h := firstTreeRouteCost_nonneg q.route
      rw [q.route_cost] at h
      linarith
    rw [firstTreeAnchoredLength_empty,← hcost]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hqnonneg

/-- Positive spatial weight factors into the traversal reserve and the
individual weighted external legs, with exactly the source factor two. -/
theorem firstTreeExternalAssignment_weight {d t : ℕ}
    (p : FirstTreeTraversalPlan) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (hcentre : ∀ i, centre i ∈ p.support)
    (a : ℝ) (ha : 0 ≤ a) (f : Fin t → Fin (2*d)) :
    Real.exp (a*anchoredTreeLength ((Finset.univ.image f).image output)) ≤
      Real.exp (2*a*p.cost) *
        ∏ i, Real.exp (2*a*occurrenceEdgeCost (centre i) (output (f i))) := by
  rw [Finset.image_image]
  have h := firstTreeExternalAssignment_length p centre (output ∘ f) hcentre
  calc
    _ ≤ Real.exp (a*(2*(p.cost + ∑ i, occurrenceEdgeCost (centre i) (output (f i))))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)
    _ = _ := by
      rw [← Real.exp_sum,← Real.exp_add,← Finset.mul_sum]
      congr 1
      ring

/-- Spatial output-rooted norm of the actual exterior word. The root
is marked before the other external legs are summed. Its convolution
value remains on the right, rather than being replaced by an unrooted
norm. This estimate is uniform in the finite output window. -/
theorem firstTreeExternalWord_spatial_rooted_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (root : Fin (2*d))
    (p : FirstTreeTraversalPlan) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (hcentre : ∀ i, centre i ∈ p.support)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ *
        Real.exp (a*anchoredTreeLength (U.image output)) else 0) ≤
      Real.exp (2*a*p.cost) *
        ∑ i : Fin t, (‖e i root‖ *
          Real.exp (2*a*occurrenceEdgeCost (centre i) (output root))) *
          ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ *
            Real.exp (2*a*occurrenceEdgeCost (centre j) (output y)) := by
  exact firstTreeExternalWord_rooted_bound e root
    (fun U => Real.exp (a*anchoredTreeLength (U.image output)))
    (fun _ => (Real.exp_pos _).le)
    (fun i y => Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)))
    (fun _ _ => (Real.exp_pos _).le) (Real.exp (2*a*p.cost)) (Real.exp_pos _).le
    (firstTreeExternalAssignment_weight p centre output hcentre a ha)

end TiltedIsing.Impl.RG
