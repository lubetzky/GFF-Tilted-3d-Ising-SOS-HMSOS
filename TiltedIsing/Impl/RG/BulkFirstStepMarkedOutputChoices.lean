-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedOutputRole
public import TiltedIsing.Impl.RG.FirstTreesAllChoices
import Mathlib.Tactic

/-! # Spatial output rooting through every fast/external choice

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The left side is the actual complete-word Berezin
cumulant. The full original labelled tree sum is bounded with its
weighted contraction kernel and one genuine output-root profile.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- All actual retained choices have the marked spatial bound with one
padded occurrence product. This includes unbalanced local input words;
only the global unbalanced choices, proved zero, are removed. -/
theorem firstBulkAllChoices_source_output_spatial_bound
    {N r m d : ℕ} {A X : Type*} [Fintype A] [Nonempty A]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → CorrectGramSpace)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (slot : Fin N → A) (hslot : ∀ j, block (slot j) = family.owner j)
    (position : A → FieldOccurrence)
    (site : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j,site j)) {j | colour j = true})
    (hw : Set.InjOn (fun j => (family.owner j,site j)) {j | colour j = false})
    (hpos : ∀ j, site j ∈ support (family.owner j))
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.image position) (root : Fin (2*d)) (a : ℝ) (ha : 0 ≤ a)
    (hC : ∀ i j, colour i = true → colour j = false →
      ENNReal.ofReal (‖C (b i) (w j)‖ *
        Real.exp (2*a*occurrenceEdgeCost (position (slot i)) (position (slot j)))) ≤
          k (site i) (site j))
    (external profile : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j) (hp : ∀ j, 0 ≤ profile j)
    (hmark : ∀ j, ‖e j root‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output root)) ≤
        external j*profile j)
    (hleg : ∀ j, (∑ y, ‖e j y‖ *
      Real.exp (2*a*occurrenceEdgeCost (position (slot j)) (output y))) ≤ external j) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + (fun j => (0,e j)))))‖ *
          Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0)) ≤
      ENNReal.ofReal ((∏ j, (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e)) *
          ∑ j, profile j) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let choices := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun E => firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let reserve := Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost position e))
  let marking := ∑ j, profile j
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  have hnonneg (E : Finset (Fin N)) : 0 ≤ ∏ j,
      firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j := by
    apply Finset.prod_nonneg
    intro j hj
    unfold firstTreeRoleSlotWeight
    split <;> first | positivity | exact he j
  have hz (U : Finset (Fin (2*d))) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + (fun j => (0,e j))))) =
          ∑ E ∈ choices, z E U := by
    simpa only [choices,z,eq_comm] using
      firstTreeActualCoefficient_balanced_choices C family colour b w e U
  calc
    _ ≤ ∑ U : Finset (Fin (2*d)), ∑ E ∈ choices, ENNReal.ofReal (if root ∈ U then
        ‖z E U‖*Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) := by
      apply Finset.sum_le_sum
      intro U hU
      by_cases hr : root ∈ U
      · simp only [hr,ite_true]
        rw [hz,← ENNReal.ofReal_sum_of_nonneg (fun E _ => by positivity),← Finset.sum_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
          (Real.exp_pos _).le)
      · simp only [hr,ite_false,ENNReal.ofReal_zero,Finset.sum_const_zero,le_refl]
    _ = ∑ E ∈ choices, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
        ‖z E U‖*Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) := Finset.sum_comm
    _ ≤ ∑ E ∈ choices, ENNReal.ofReal
        ((∏ j, firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j)*
          reserve*marking)*trees := by
      apply Finset.sum_le_sum
      intro E hE
      have hbalance := (Finset.mem_filter.mp hE).2
      apply firstBulkRole_source_output_spatial_bound C family
        (firstTreeChoiceRole colour E) hbalance b w e u v heven ?_
        block inputs hinput slot hslot position site support k hk ?_ ?_ hpos
        output marks hm root a ha ?_ external profile he hp hmark hleg
      · intro i j hi hj
        exact hgram i j (firstTreeChoiceRole_black_colour colour E i hi)
          (firstTreeChoiceRole_white_colour colour E j hj)
      · intro i hi j hj hij
        exact hb (firstTreeChoiceRole_black_colour colour E i hi)
          (firstTreeChoiceRole_black_colour colour E j hj) hij
      · intro i hi j hj hij
        exact hw (firstTreeChoiceRole_white_colour colour E i hi)
          (firstTreeChoiceRole_white_colour colour E j hj) hij
      · intro i j hi hj
        exact hC i j (firstTreeChoiceRole_black_colour colour E i hi)
          (firstTreeChoiceRole_white_colour colour E j hj)
    _ = ENNReal.ofReal ((∑ E ∈ choices,
        ∏ j, firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j)*
          reserve*marking)*trees := by
      rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg
        (fun E _ => mul_nonneg (mul_nonneg (hnonneg E) (Real.exp_pos _).le)
          (Finset.sum_nonneg (fun j _ => hp j))),← Finset.sum_mul,← Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun j _ => hp j))
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact firstTreeChoiceSlotWeight_sum_le colour choices u v external he

end TiltedIsing.Impl.RG
