-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryNorm
import Mathlib.Tactic

/-! # Uniform count with a fixed native emitted degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The same reserve bounds all connected arities, including a single
vertex. At arity one this also counts the identity selection, so it
bounds the smaller family of contracted self indices. -/
theorem emittedNative_retainedCount_le {r : ℕ} (f : Fin (r+1) → ℕ) (n : ℕ)
    {τ lam : ℝ} (hτ : 0 ≤ τ) (hτ₈ : τ ≤ 1/8) (hlam : 0 ≤ lam) :
    let box := Fintype.piFinset (fun i => Finset.range (f i + 1))
    let retained := box.filter (fun e => ∑ i, e i = n)
    let count (e : Fin (r+1) → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * τ ^ (f i-e i)
    (lam^r / ((r+1).factorial : ℝ)) * (∑ e ∈ retained, count e) ≤ (2 : ℝ)^n * lam^r := by
  cases r with
  | zero =>
    intro box retained count
    simp only [pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one]
    have hω (e : Fin 1 → ℕ) (he : e ∈ retained) :
        (1/2 : ℝ)^n * count e ≤ ((f 0).choose (e 0) : ℝ) * (1/2 : ℝ)^(e 0) *
          τ^(f 0-e 0) := by
      have h := (Finset.mem_filter.mp he).2
      change (∑ i : Fin 1, e i) = n at h
      rw [Fin.sum_univ_one] at h
      rw [← h]
      have hc : (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) ≤ 1 := by
        exact_mod_cast jetKernelOneStep_single_assignment_count (fun i => f i - e i)
      unfold count
      rw [show (∏ i : Fin (0+1), ((f i).choose (e i) : ℝ) * τ^(f i-e i)) =
        ((f 0).choose (e 0) : ℝ) * τ^(f 0-e 0) from Fin.prod_univ_one _]
      calc
        _ ≤ (1/2 : ℝ)^(e 0) * (1 * (((f 0).choose (e 0) : ℝ) * τ^(f 0-e 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
        _ = _ := by ring
    have hsum : (1/2 : ℝ)^n * ∑ e ∈ retained, count e ≤ 1 := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ e ∈ retained, ((f 0).choose (e 0) : ℝ) * (1/2 : ℝ)^(e 0) * τ^(f 0-e 0) :=
          Finset.sum_le_sum fun e he => hω e he
        _ ≤ ∑ e ∈ box, ((f 0).choose (e 0) : ℝ) * (1/2 : ℝ)^(e 0) * τ^(f 0-e 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ∑ e ∈ Finset.range (f 0+1), ((f 0).choose e : ℝ) * (1/2 : ℝ)^e * τ^(f 0-e) := by
          apply Finset.sum_bij (fun e _ => e 0)
          · exact fun _ h => Fintype.mem_piFinset.mp h 0
          · intro a _ b _ h
            exact funext fun i => by fin_cases i; exact h
          · intro e he
            exact ⟨fun _ => e, Fintype.mem_piFinset.mpr (fun i => by fin_cases i; exact he), rfl⟩
          · intros; rfl
        _ = (1/2 + τ)^(f 0) := by
          simpa only [mul_assoc, mul_comm, mul_left_comm] using (add_pow (1/2 : ℝ) τ (f 0)).symm
        _ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    refine le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : (0 : ℝ) < 1/2) n)
    calc
      _ ≤ 1 := hsum
      _ = (1/2 : ℝ)^n * (2 : ℝ)^n := by
        rw [← mul_pow, show (1/2 : ℝ)*2 = 1 by norm_num, one_pow]
  | succ r =>
    intro box retained count
    have h := emittedField_countedBranching_le_of_nativeReserve f (by omega) n hτ hτ₈ hlam
    simp only at h
    change (4 * lam^(r+1) / (((r+1)+1).factorial : ℝ)) * _ ≤ _ at h
    have hpos : 1 ≤ (((r+1)+1 : ℕ) : ℝ) * (((r+1)+1-1 : ℕ) : ℝ) := by
      have h₁ : 1 ≤ (((r+1)+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (r+1)+1)
      have h₂ : 1 ≤ (((r+1)+1-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (r+1)+1-1)
      exact one_le_mul_of_one_le_of_one_le h₁ h₂
    have hf : (4 : ℝ) / ((((r+1)+1 : ℕ) : ℝ) * (((r+1)+1-1 : ℕ) : ℝ)) ≤ 4 :=
      div_le_self (by norm_num) hpos
    have hp : (1/2 : ℝ)^((r+1)+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hBound := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hf (pow_nonneg hlam (r+1))) hp
        (by positivity) (by positivity)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 by norm_num)
    convert h.trans hBound using 1 <;> ring

end TiltedIsing.Impl.RG.Packet3

