-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesChoiceCumulantBound
public import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
import Mathlib.Tactic

/-! # The full actual cumulant has the independent padded node bound

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. This finite comparison includes every
fast/external choice in the original complete input words. It is a
helper for summing actual effective coefficients, not a source node.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

section Bound
variable {N r m d : ℕ} {X : Type*}
variable (C : Matrix (Fin m) (Fin m) ℂ)
variable (family : GaussianOccurrenceFamily (Fin (r+1)) N)
variable (colour : Fin N → Bool) (b w : Fin N → Fin m)
variable (e : Fin N → GeneratorSpace d) (u v : Fin N → CorrectGramSpace)
variable (heven : ∀ i, Even (family.words i).length)
variable (hgram : ∀ i j, colour i = true → colour j = false → C (b i) (w j) = ⟪u i,v j⟫_ℂ)
variable (position : Fin N → X) (support : Fin (r+1) → Finset X)
variable (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
variable (hb : Set.InjOn (fun j => (family.owner j,position j)) {j | colour j = true})
variable (hw : Set.InjOn (fun j => (family.owner j,position j)) {j | colour j = false})
variable (hpos : ∀ j, position j ∈ support (family.owner j))
variable (hC : ∀ i j, colour i = true → colour j = false →
  ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
variable (weight : Finset (Fin (2*d)) → ℝ) (hweight : ∀ U, 0 ≤ weight U)
variable (leg : Fin N → Fin (2*d) → ℝ) (external : Fin N → ℝ)
variable (he : ∀ j, 0 ≤ external j)
variable (hcover : ∀ E : Finset (Fin N),
  ∀ h : firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
    firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack,
  ∀ f : Fin (firstTreeRoleCount (firstTreeChoiceRole colour E) .external) → Fin (2*d),
  weight (Finset.univ.image f) ≤
    ∏ i, leg (firstTreeRoleExternalSlot (firstTreeChoiceRole colour E) h i) (f i))
variable (hleg : ∀ j, (∑ x : Fin (2*d), ‖e j x‖*leg j x) ≤ external j)
variable (hlegnonneg : ∀ j, 0 ≤ ∑ x : Fin (2*d), ‖e j x‖*leg j x)

include heven hgram hsymm hb hw hpos hC hweight he hcover hleg hlegnonneg

/-- The actual cumulant, with fast plus external at every occurrence,
is bounded by one padded occurrence product times the complete finite
support-tree sum. No balance condition is imposed on individual inputs. -/
theorem firstTreeAllChoices_weighted_support_bound :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w +
          (fun j => (0,e j)))))‖ * weight U)) ≤
      ENNReal.ofReal (∏ j,
        (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖)) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let choices := (Finset.univ : Finset (Finset (Fin N))).filter
    (fun E => firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
  let z := fun E U => (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (family.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E) b w e)))
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  have hz (U : Finset (Fin (2*d))) :
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeOriginalFastVectors colour b w + (fun j => (0,e j))))) =
          ∑ E ∈ choices, z E U := by
    simpa only [choices,z,eq_comm] using
      firstTreeActualCoefficient_balanced_choices C family colour b w e U
  calc
    _ ≤ ∑ U : Finset (Fin (2*d)), ∑ E ∈ choices,
        ENNReal.ofReal (‖z E U‖*weight U) := by
      apply Finset.sum_le_sum
      intro U hU
      rw [hz,← ENNReal.ofReal_sum_of_nonneg
        (fun E hE => mul_nonneg (norm_nonneg _) (hweight U)),← Finset.sum_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (hweight U)
      exact norm_sum_le _ _
    _ = ∑ E ∈ choices, ∑ U : Finset (Fin (2*d)),
        ENNReal.ofReal (‖z E U‖*weight U) := Finset.sum_comm
    _ ≤ ∑ E ∈ choices, ENNReal.ofReal (∏ j,
        firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j)*trees := by
      apply Finset.sum_le_sum
      intro E hE
      have hbalance := (Finset.mem_filter.mp hE).2
      refine firstTreeRoleCoefficient_weighted_support_bound C family
        (firstTreeChoiceRole colour E) hbalance b w e u v heven ?_
        position support k hsymm ?_ ?_ hpos ?_
        weight hweight leg external he (hcover E hbalance) hleg hlegnonneg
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
    _ = ENNReal.ofReal (∑ E ∈ choices, ∏ j,
        firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j)*trees := by
      rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
      intro E hE
      apply Finset.prod_nonneg
      intro j hj
      unfold firstTreeRoleSlotWeight
      split <;> first | positivity | exact he j
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (firstTreeChoiceSlotWeight_sum_le colour choices u v external he)) (bot_le : 0 ≤ trees)
end Bound

end TiltedIsing.Impl.RG
