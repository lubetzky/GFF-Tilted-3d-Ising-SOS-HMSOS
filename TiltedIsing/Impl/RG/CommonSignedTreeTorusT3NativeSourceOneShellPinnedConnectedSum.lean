-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedDegreeSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellUnaryCount
import Mathlib.Tactic

/-! # The connected chart sum including its unary order -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem singletonAllocation :
    Finset.univ.erase (fun _ : Fin 1 => false) = {fun _ => true} := by
  ext a
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
  constructor
  · intro h
    have ha : a 0 = true := by
      cases hi : a 0
      · exfalso
        apply h
        funext i
        rwa [Fin.eq_zero i]
      · rfl
    funext i
    rwa [Fin.eq_zero i]
  · intro h
    subst a
    exact fun h => Bool.noConfusion (congrFun h 0)

private theorem singletonDegreeSum {cap : ℕ} (f : (Fin 1 → Fin cap) → ℝ) :
    ∑ d, f d = ∑ j : Fin cap, f (fun _ => j) := by
  let e : (Fin 1 → Fin cap) ≃ Fin cap :=
    { toFun := fun d => d 0
      invFun := fun j _ => j
      left_inv := fun d => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro d
  apply congrArg f
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- Sum all retained orders from one per-allocation estimate. The unary
and branching contributions use the same finite-size prefactor. -/
theorem sourcedMixedPinned_connected_series_le_of_selected
    {cap : ℕ} {E : Type*} [NormedAddCommGroup E]
    (A B Λ P w : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P)
    (hw : 0 < w) (hreserve : A + 4 * B ≤ 1)
    (u v : Fin cap → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hsmall : Λ * (∑ i, u i) + P * (∑ i, v i) ≤ 1)
    (f : (r : ℕ) → (Fin (r + 1) → Fin cap) → (Fin (r + 1) → Bool) → E)
    (hbound : ∀ r d a (root : Fin (r + 1)), a root = true →
      ‖f r d a‖ ≤ w * (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
        (v (d root) * ∏ j : {j : Fin (r + 1) // j ≠ root},
          if a j.val then P * v (d j.val) else Λ * u (d j.val)))) :
    let order (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ => false), ∑ d, f r d a
    Summable (fun r => ‖order r‖) ∧ (∑' r, ‖order r‖) ≤ 6 * w * ∑ i, v i := by
  intro order
  have hBranch (r : ℕ) :
      ‖order (r + 1)‖ ≤
        w * (4 / (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) * (1 / 2 : ℝ) ^ (r + 2)) *
          (((r + 2 : ℕ) : ℝ) * ∑ i, v i) := by
    unfold order
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)).trans ?_
    rw [Finset.sum_comm]
    exact sourcedMixedPinned_degreeAllocation_sum_le_of_selected (by omega) A B Λ P w
      hA hB hΛ hP hw hreserve u v hu hv hsmall (fun d a => ‖f (r + 1) d a‖) (hbound (r + 1))
  have hUnary : ‖order 0‖ ≤ 4 * w * ∑ i, v i := by
    change ‖∑ a ∈ Finset.univ.erase (fun _ : Fin 1 => false), ∑ d, f 0 d a‖ ≤ _
    rw [singletonAllocation, Finset.sum_singleton]
    refine (norm_sum_le _ _).trans ?_
    rw [singletonDegreeSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have ht := hbound 0 (fun _ => j) (fun _ => true) 0 rfl
    letI noNonroot : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.property (Fin.eq_zero i.val)⟩
    simp only [Finset.prod_of_isEmpty, mul_one] at ht
    have hOne : A + B ≤ 1 := by linarith
    have hc : jetKernelOneStepCountedBranching (fun _ : Fin 1 => j.val + 2) A B 1 ≤ 4 :=
      (jetKernelOneStep_counted_single_le _ A B hA hB).trans
        (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (add_nonneg hA hB) hOne))
    exact ht.trans (by
      rw [mul_comm 4 w, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (hv _)) hw.le)
  obtain ⟨hSumBranch, hNormBranch⟩ := sourcedMixedPinned_branching_series_le_of_order_bounds
    w (∑ i, v i) hw.le (Finset.sum_nonneg fun i _ => hv i)
    (fun r => ‖order (r + 1)‖) (fun _ => norm_nonneg _) hBranch
  have hSum : Summable (fun r => ‖order r‖) := (summable_nat_add_iff 1).mp hSumBranch
  refine ⟨hSum, ?_⟩
  have hSplit := hSum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hSplit
  rw [← hSplit]
  linarith

end TiltedIsing.Impl.RG
