-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleWeights
public import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # Sum every actual fast/external choice before the support-tree sum

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The cumulant on the left contains
fast plus external vectors at every original occurrence. Its independent
choices are expanded exactly, the unbalanced choices vanish, and the
remaining costs are summed into the padded product over original slots.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Nonnegativity of the actual retained-choice exterior cost. -/
theorem firstTreeRoleExternalCost_nonneg {N r d : ℕ}
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → CorrectGramSpace)
    (U : Finset (Fin (2*d))) :
    0 ≤ firstTreeRoleExternalCost role h family e u v U := by
  unfold firstTreeRoleExternalCost firstTreeActualExternalCost firstTreeNodeGramWeight
  positivity

/-- Exact original-slot product for a specified fast subset. -/
theorem firstTreeChoiceSlotWeight_product {N : ℕ} (colour : Fin N → Bool)
    (E : Finset (Fin N)) (u v : Fin N → CorrectGramSpace) (external : Fin N → ℝ) :
    (∏ j, firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j) =
      (∏ j ∈ E, if colour j then max 1 ‖u j‖ else max 1 ‖v j‖) *
        ∏ j ∈ Eᶜ, external j := by
  have he (j : Fin N) :
      firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j =
        if j ∈ E then (if colour j then max 1 ‖u j‖ else max 1 ‖v j‖) else external j := by
    by_cases h : j ∈ E <;> cases hc : colour j <;>
      simp [firstTreeRoleSlotWeight,firstTreeChoiceRole,h,hc]
  simp_rw [he]
  rw [Finset.prod_ite]
  have hnot : Finset.univ.filter (fun j => j ∉ E) = Eᶜ := by ext j; simp
  rw [hnot]
  simp

/-- Any family of balanced choice costs is bounded by the complete
independent padded product. -/
theorem firstTreeChoiceSlotWeight_sum_le {N : ℕ} (colour : Fin N → Bool)
    (choices : Finset (Finset (Fin N))) (u v : Fin N → CorrectGramSpace)
    (external : Fin N → ℝ) (he : ∀ j, 0 ≤ external j) :
    (∑ E ∈ choices, ∏ j,
      firstTreeRoleSlotWeight (firstTreeChoiceRole colour E) u v external j) ≤
      ∏ j, (external j + if colour j then max 1 ‖u j‖ else max 1 ‖v j‖) := by
  simp_rw [firstTreeChoiceSlotWeight_product]
  convert firstTreeRestrictedChoiceSum_le
    (fun j => if colour j then max 1 ‖u j‖ else max 1 ‖v j‖) external
    (fun j => by split_ifs <;> positivity) he choices using 1
  congr 1
  funext j
  exact add_comm _ _

/-- One actual retained-choice coefficient summed with its output weight
and then bounded by its original-slot budgets. -/
theorem firstTreeRoleCoefficient_weighted_support_bound
    {N r m d : ℕ} {X : Type*}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
    (u v : Fin N → CorrectGramSpace)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (position : Fin N → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Set.InjOn (fun j => (family.owner j,position j)) {j | role j = .fastBlack})
    (hw : Set.InjOn (fun j => (family.owner j,position j)) {j | role j = .fastWhite})
    (hpos : ∀ j, position j ∈ support (family.owner j))
    (hC : ∀ i j, role i = .fastBlack → role j = .fastWhite →
      ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (position i) (position j))
    (weight : Finset (Fin (2*d)) → ℝ) (hweight : ∀ U, 0 ≤ weight U)
    (leg : Fin N → Fin (2*d) → ℝ) (external : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j)
    (hcover : ∀ f : Fin (firstTreeRoleCount role .external) → Fin (2*d),
      weight (Finset.univ.image f) ≤ ∏ i, leg (firstTreeRoleExternalSlot role h i) (f i))
    (hleg : ∀ j, (∑ x : Fin (2*d), ‖e j x‖*leg j x) ≤ external j)
    (hlegnonneg : ∀ j, 0 ≤ ∑ x : Fin (2*d), ‖e j x‖*leg j x) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (firstTreeRoleVectors role b w e)))‖ * weight U)) ≤
      ENNReal.ofReal (∏ j, firstTreeRoleSlotWeight role u v external j) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  let trees := ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
      (support (firstTreeLabelledParent T j)) (support j.succ)
  calc
    _ ≤ ∑ U : Finset (Fin (2*d)),
        ENNReal.ofReal (firstTreeRoleExternalCost role h family e u v U * weight U)*trees := by
      apply Finset.sum_le_sum
      intro U hU
      rw [ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_mul (firstTreeRoleExternalCost_nonneg role h family e u v U)]
      have hbnd := firstTreeRoleCoefficient_le_supportProducts role h C family b w e u v
        heven hgram U position support k hsymm hb hw hpos hC
      simpa only [trees,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_right hbnd (bot_le : 0 ≤ ENNReal.ofReal (weight U))
    _ = ENNReal.ofReal (∑ U, firstTreeRoleExternalCost role h family e u v U * weight U) *
        trees := by
      rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
        (fun U hU => mul_nonneg (firstTreeRoleExternalCost_nonneg role h family e u v U)
          (hweight U))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (firstTreeRoleExternalCost_sum_le role h family e u v weight hweight leg external
        he hcover hleg hlegnonneg)) (bot_le : 0 ≤ trees)

end TiltedIsing.Impl.RG
