-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic

/-! # Counting the ordered plane correction layouts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ENNReal Classical

/-- Sum uniform spatial caps over the original output permutations and
compatible branching histories, keeping the contracted occurrence
capacities of the actual datum. -/
theorem uvPlaneCorrection_layoutSum_le_of_historyMass {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (hr : 1 ≤ r)
    (M : Equiv.Perm (Fin n) → JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : ∀ π h, M π h ≤ B) :
    (∑ π, ∑ h, M π h) ≤
      (n.factorial : ℝ≥0∞) * (((r-1).factorial : ℝ≥0∞) / 2^(r+1) *
        ∏ i, (4 : ℝ≥0∞) ^ Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = i}) * B := by
  classical
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let k (i : Fin (r+1)) := Nat.card {j : Fin q ⊕ Fin q //
    Sum.elim a.blackVertex a.whiteVertex j = i}
  let P : ℝ≥0∞ := ∏ i, (4 : ℝ≥0∞) ^ k i
  have hN := jetKernelOneStep_wick_histories_four_reserve a.blackVertex a.whiteVertex
    (show 2 ≤ r+1 by omega)
  have hcast : (2 : ℝ≥0∞) ^ (r+1) * (Nat.card H : ℝ≥0∞) ≤
      ((r-1).factorial : ℝ≥0∞) * P := by
    have hs : r+1-2 = r-1 := by omega
    rw [hs] at hN
    have hE : ((2 ^ (r+1) * Nat.card H : ℕ) : ℝ≥0∞) ≤
        (((r-1).factorial * ∏ i, 4 ^ k i : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hN
    simpa only [P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using hE
  have hcnt : (Fintype.card H : ℝ≥0∞) ≤ (((r-1).factorial : ℝ≥0∞) / 2^(r+1)) * P := calc
    _ ≤ (((r-1).factorial : ℝ≥0∞) * P) / 2^(r+1) := by
      rw [← Nat.card_eq_fintype_card, ENNReal.le_div_iff_mul_le
        (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      exact (mul_comm _ _).le.trans hcast
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  calc
    _ ≤ ∑ _π : Equiv.Perm (Fin n), ∑ _h : H, B :=
      Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun h _ => hB π h
    _ = (n.factorial : ℝ≥0∞) * ((Fintype.card H : ℝ≥0∞) * B) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' hcnt le_rfl)

/-- The self correction has at most one compatible history for each
ordered output, including when several pairs are contracted. -/
theorem uvPlaneCorrection_selfLayoutSum_le_of_historyMass {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q+q+n))
    (M : Equiv.Perm (Fin n) → JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : ∀ π h, M π h ≤ B) :
    (∑ π, ∑ h, M π h) ≤ (n.factorial : ℝ≥0∞) * B := by
  classical
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  have hcnt : Fintype.card H ≤ 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact (jetKernelOneStep_wick_histories_card_le a.blackVertex a.whiteVertex).trans
      (jetKernelOneStep_single_assignment_count _)
  have hcnt' : (Fintype.card H : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcnt
  calc
    _ ≤ ∑ _π : Equiv.Perm (Fin n), ∑ _h : H, B :=
      Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun h _ => hB π h
    _ = (n.factorial : ℝ≥0∞) * ((Fintype.card H : ℝ≥0∞) * B) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' le_rfl (by simpa only [one_mul] using mul_le_mul' hcnt' (le_rfl (a := B)))

end TiltedIsing.Impl.RG.Packet3
