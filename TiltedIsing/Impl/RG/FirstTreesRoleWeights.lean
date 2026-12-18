-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
public import TiltedIsing.Impl.RG.FirstTreesExternalWords
public import TiltedIsing.Impl.RG.FirstTreesChoiceProducts
import Mathlib.Tactic

/-! # Exact cost of a retained-fast choice on the original slots

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The canonical role enumeration
preserves the entire product of occurrence costs. This is the linkage
between actual external Berezin coefficients and independent padded
node envelopes; no extra factor per occurrence is introduced.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

variable {N : ℕ} (role : Fin N → FirstTreeFieldRole)
variable (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)

/-- Exact regrouping of all original occurrences into their three roles. -/
theorem firstTreeRole_product (f : Fin N → ℝ) :
    (∏ j, f j) =
      ((∏ i, f (firstTreeRoleBlackSlot role h i)) *
        ∏ i, f (firstTreeRoleWhiteSlot role h i)) *
          ∏ i, f (firstTreeRoleExternalSlot role h i) := by
  calc
    _ = ∏ j, f (firstTreeBalancedRoleEnum role h j) :=
      (Fintype.prod_equiv (firstTreeBalancedRoleEnum role h) _ _ (fun j => rfl)).symm
    _ = _ := by rw [Fin.prod_univ_add,Fin.prod_univ_add]; rfl

/-- The cost assigned to an original occurrence after fixing its role. -/
noncomputable def firstTreeRoleSlotWeight
    (u v : Fin N → CorrectGramSpace) (external : Fin N → ℝ) (j : Fin N) : ℝ :=
  match role j with
  | .fastBlack => max 1 ‖u j‖
  | .fastWhite => max 1 ‖v j‖
  | .external => external j

/-- The regrouped residual Gram factors and external-leg budgets equal
one product over the actual original occurrences. -/
theorem firstTreeRoleSlotWeight_product
    (u v : Fin N → CorrectGramSpace) (external : Fin N → ℝ) :
    (∏ j, firstTreeRoleSlotWeight role u v external j) =
      ((∏ i, max 1 ‖u (firstTreeRoleBlackSlot role h i)‖) *
        ∏ i, max 1 ‖v (firstTreeRoleWhiteSlot role h i)‖) *
          ∏ i, external (firstTreeRoleExternalSlot role h i) := by
  rw [firstTreeRole_product role h]
  simp only [firstTreeRoleSlotWeight,firstTreeRoleBlackSlot_role,
    firstTreeRoleWhiteSlot_role,firstTreeRoleExternalSlot,
    firstTreeBalancedRoleEnum_external]

/-- Weighted sum of the actual exterior costs of one retained choice.
Every external slot is evaluated before passing to its convolution
budget. The Gram factor belongs to the same retained choice. -/
theorem firstTreeRoleExternalCost_sum_le {r d : ℕ}
    (family : GaussianOccurrenceFamily (Fin (r+1)) N)
    (e : Fin N → GeneratorSpace d) (u v : Fin N → CorrectGramSpace)
    (weight : Finset (Fin (2*d)) → ℝ) (hw : ∀ U, 0 ≤ weight U)
    (leg : Fin N → Fin (2*d) → ℝ) (external : Fin N → ℝ)
    (he : ∀ j, 0 ≤ external j)
    (hcover : ∀ f : Fin (firstTreeRoleCount role .external) → Fin (2*d),
      weight (Finset.univ.image f) ≤
        ∏ i, leg (firstTreeRoleExternalSlot role h i) (f i))
    (hleg : ∀ j, (∑ x : Fin (2*d), ‖e j x‖*leg j x) ≤ external j)
    (hlegnonneg : ∀ j, 0 ≤ ∑ x : Fin (2*d), ‖e j x‖*leg j x) :
    (∑ U, firstTreeRoleExternalCost role h family e u v U * weight U) ≤
      ∏ j, firstTreeRoleSlotWeight role u v external j := by
  let G := (∏ i, max 1 ‖u (firstTreeRoleBlackSlot role h i)‖) *
    ∏ i, max 1 ‖v (firstTreeRoleWhiteSlot role h i)‖
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have heq (U : Finset (Fin (2*d))) :
      firstTreeRoleExternalCost role h family e u v U =
        G*‖(monomialBasis d).coord U
          (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
            (e ∘ firstTreeRoleExternalSlot role h))‖ := by
    unfold firstTreeRoleExternalCost firstTreeActualExternalCost
    rw [firstTreeNodeGramWeight_prod]
    rfl
  simp_rw [heq,mul_assoc]
  rw [← Finset.mul_sum,firstTreeRoleSlotWeight_product role h]
  apply mul_le_mul_of_nonneg_left _ hG
  calc
    _ ≤ 1 * ∏ i, ∑ x : Fin (2*d),
        ‖(e ∘ firstTreeRoleExternalSlot role h) i x‖ *
          leg (firstTreeRoleExternalSlot role h i) x :=
      firstTreeExternalWord_product_bound _ weight hw
        (fun i => leg (firstTreeRoleExternalSlot role h i)) 1 (by simpa using hcover)
    _ ≤ _ := by
      rw [one_mul]
      exact Finset.prod_le_prod₀ (fun i hi => hlegnonneg _)
        (fun i hi => hleg _)

end TiltedIsing.Impl.RG
