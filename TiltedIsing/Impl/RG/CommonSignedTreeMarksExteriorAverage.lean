-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedPattern
import Mathlib.Tactic

/-! # Exterior alternation retains the positive anchored mass -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal

/-- The full symmetric exterior weight permits the permutation average
to be summed with coefficient one, including the vacuum case. -/
theorem correctionExteriorAverage_tsum_le
    {L X : Type*} {n : ℕ} (row : (Fin n → L) → (Fin n → X) → ℂ)
    (weight : (Fin n → L × X) → ℝ) (hw : ∀ z, 0 ≤ weight z)
    (hperm : ∀ z (π : Equiv.Perm (Fin n)), weight (z ∘ π) = weight z) :
    (∑' z : Fin n → L × X,
      ENNReal.ofReal (‖jetKernelOneStepAlternating row
        (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * weight z)) ≤
    ∑' z : Fin n → L × X, ENNReal.ofReal (‖row (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * weight z) := by
  let M (z : Fin n → L × X) :=
    ENNReal.ofReal (‖row (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * weight z)
  let b : ℝ := (n.factorial : ℝ)⁻¹
  have hb : 0 ≤ b := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hrow (z : Fin n → L × X) :
      ENNReal.ofReal (‖jetKernelOneStepAlternating row
        (Prod.fst ∘ z) (Prod.snd ∘ z)‖ * weight z) ≤
      ENNReal.ofReal b * ∑ π : Equiv.Perm (Fin n), M (z ∘ π) := by
    have hnorm (π : Equiv.Perm (Fin n)) : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
    rw [jetKernelOneStepAlternating, norm_mul, norm_inv, norm_natCast]
    calc
      _ ≤ ENNReal.ofReal (b * (∑ π : Equiv.Perm (Fin n),
          ‖row (Prod.fst ∘ (z ∘ π)) (Prod.snd ∘ (z ∘ π))‖) * weight z) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (hw z)
        apply mul_le_mul_of_nonneg_left _ hb
        refine (norm_sum_le (s := Finset.univ) (fun π : Equiv.Perm (Fin n) =>
          (Equiv.Perm.sign π : ℂ) * row ((Prod.fst ∘ z) ∘ π) ((Prod.snd ∘ z) ∘ π))).trans_eq ?_
        simp only [norm_mul, hnorm, one_mul, Function.comp_assoc]
      _ = _ := by
        rw [mul_assoc, ENNReal.ofReal_mul hb, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
        · simp only [M, hperm]
        · exact fun _ _ => mul_nonneg (norm_nonneg _) (hw z)
  refine (ENNReal.tsum_le_tsum hrow).trans_eq ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have reindex (π : Equiv.Perm (Fin n)) : (∑' z, M (z ∘ π)) = ∑' z, M z :=
    (Equiv.arrowCongr π.symm (Equiv.refl (L × X))).tsum_eq M
  simp only [reindex, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hb, inv_mul_cancel₀ hn,
    ENNReal.ofReal_one, one_mul]

end TiltedIsing.Impl.RG.P188
