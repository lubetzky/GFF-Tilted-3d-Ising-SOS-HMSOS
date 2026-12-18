-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-!
# The positive BBF sum on the counted history carrier
 This module connects the actual finite
BBF history sum to the previously established tree-assignment reserve.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A tree and one of its actual endpoint-compatible deletion histories. -/
abbrev JetKernelOneStepWickHistories {s q : ℕ} (b w : Fin q → Fin s) :=
  (T : {S : Finset (ForestPair (Fin s)) // S ∈ wickSpanningTrees}) ×
    {h : ContractionHistory q T.val.toList.length //
      h ∈ compatibleContractionHistories T.val.toList b w}

/-- The complete history carrier embeds in the counted local assignments. -/
theorem jetKernelOneStep_wick_histories_card_le {s q : ℕ}
    (b w : Fin q → Fin s) :
    Nat.card (JetKernelOneStepWickHistories b w) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v})) := by
  calc
    _ = ∑ S ∈ wickSpanningTrees (V := Fin s),
        (compatibleContractionHistories S.toList b w).card := by
      simp only [JetKernelOneStepWickHistories, Nat.card_eq_fintype_card,
        Fintype.card_sigma, Fintype.card_coe]
      exact Finset.sum_coe_sort (wickSpanningTrees (V := Fin s))
        (fun S => (compatibleContractionHistories S.toList b w).card)
    _ ≤ _ := jetKernelOneStep_wick_histories_sum_le_assigned b w

/-- The actual compatible histories satisfy the full power-of-four
reserve, with one retained factor two per input. -/
theorem jetKernelOneStep_wick_histories_four_reserve {s q : ℕ}
    (b w : Fin q → Fin s) (hs : 2 ≤ s) :
    2 ^ s * Nat.card (JetKernelOneStepWickHistories b w) ≤
      (s - 2).factorial * ∏ v,
        4 ^ (Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v}) := by
  exact (Nat.mul_le_mul_left _ (jetKernelOneStep_wick_histories_card_le b w)).trans
    (jetKernelOneStep_wickTree_assignments_four_reserve _ hs)

/-- The original positive BBF sum is exactly a sum over the counted
history carrier. No compatible history is dropped or counted twice. -/
theorem jetKernelOneStep_majorant_eq_history_sum {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) (R : ℝ) :
    jetKernelOneStepWickMajorant a C R =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        ‖contractionCovarianceProduct C h.2.val‖ *
          R ^ (2 * (q - h.1.val.toList.length)) := by
  rw [jetKernelOneStepWickMajorant, Fintype.sum_sigma]
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro T _
  exact (Finset.sum_coe_sort _ _).symm

/-- `F h` is one nonnegative complete spatial BBF
integrand after the exact occurrence/relative-coordinate reindexing.
Its convergence and product estimate are supplied, for example, by
`jetKernelOneStep_graph_spatial_sum` from primitive row and input bounds.
The conclusion sums the ACTUAL finite compatible histories and bounds
them by the counted assignment carrier. The kernel's signed norm is
not a hypothesis of this helper. -/
theorem jetKernelOneStep_history_spatial_sum_le_count
    {Z : Type*} {s q : ℕ} (b w : Fin q → Fin s)
    (F : JetKernelOneStepWickHistories b w → Z → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hFs : ∀ h, Summable (F h))
    (hF : ∀ h, (∑' z, F h z) ≤ M) :
    Summable (fun z => ∑ h, F h z) ∧
      (∑' z, ∑ h, F h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v})) : ℝ) * M := by
  refine ⟨summable_sum (fun h _ => hFs h), ?_⟩
  rw [Summable.tsum_finsetSum (fun h _ => hFs h)]
  calc
    _ ≤ ∑ _h : JetKernelOneStepWickHistories b w, M := Finset.sum_le_sum (fun h _ => hF h)
    _ = (Nat.card (JetKernelOneStepWickHistories b w) : ℝ) * M := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast jetKernelOneStep_wick_histories_card_le b w) hM

end TiltedIsing.Impl.RG
