-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedAllocations

/-! # Sum the counted one-shell errors over degrees and source allocations -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- With one sourced child distinguished, the fixed-degree comparison
sums over degrees and allocations with its original scalar factor.
Only the nonroot sourced children use the parent point cost. -/
theorem sourcedMixedPinned_degreeAllocation_sum_le_of_selected
    {n cap : ℕ} (hn : 2 ≤ n)
    (A B Λ P w : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (hw : 0 < w)
    (hreserve : A + 4 * B ≤ 1)
    (u v : Fin cap → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hsmall : Λ * (∑ i, u i) + P * (∑ i, v i) ≤ 1)
    (f : (Fin n → Fin cap) → (Fin n → Bool) → ℝ)
    (hbound : ∀ d a (root : Fin n), a root = true →
      f d a ≤ w * (jetKernelOneStepCountedBranching (fun i => (d i).val + 2) A B 1 *
        (v (d root) * ∏ j : {j : Fin n // j ≠ root},
          if a j.val then P * v (d j.val) else Λ * u (d j.val)))) :
    (∑ d, ∑ a ∈ Finset.univ.erase (fun _ => false), f d a) ≤
      w * (4 / ((n : ℝ) * (n - 1 : ℕ)) * (1 / 2 : ℝ) ^ n) * ((n : ℝ) * ∑ i, v i) := by
  let C := 4 / ((n : ℝ) * (n - 1 : ℕ)) * (1 / 2 : ℝ) ^ n
  have hC : 0 < C := by
    have hprev : 0 < n - 1 := by omega
    dsimp only [C]
    positivity
  let W (i : Fin cap) := Λ * u i + P * v i
  have hW (i : Fin cap) : 0 ≤ W i :=
    add_nonneg (mul_nonneg hΛ (hu i)) (mul_nonneg hP (hv i))
  have hWsmall : ∑ i, W i ≤ 1 := by
    simpa only [W, Finset.sum_add_distrib, ← Finset.mul_sum] using hsmall
  let F (i : Fin n) (d : Fin n → Fin cap) :=
    v (d i) * ∏ j : {j : Fin n // j ≠ i}, W (d j.val)
  have hfin (d : Fin n → Fin cap) :
      (∑ a ∈ Finset.univ.erase (fun _ : Fin n => false), f d a) ≤ (w * C) * ∑ i, F i d := by
    have hCount : jetKernelOneStepCountedBranching (fun i : Fin n => (d i).val + 2) A B 1 ≤ C := by
      simpa only [jetKernelOneStepCountedBranching, C, one_pow, mul_one] using
        jetKernelOneStep_counted_branching_reserve (fun i : Fin n => (d i).val + 2) hn A B 1
          hA hB zero_le_one hreserve
    have hterm (a : Fin n → Bool) (i : Fin n) (hi : a i = true) :
        f d a ≤ (w * C) * (v (d i) * ∏ j : {j : Fin n // j ≠ i},
          if a j.val then P * v (d j.val) else Λ * u (d j.val)) := by
      have hProd : 0 ≤ v (d i) * ∏ j : {j : Fin n // j ≠ i},
          if a j.val then P * v (d j.val) else Λ * u (d j.val) := by
        refine mul_nonneg (hv _) (Finset.prod_nonneg fun j _ => ?_)
        split_ifs
        · exact mul_nonneg hP (hv _)
        · exact mul_nonneg hΛ (hu _)
      rw [mul_assoc]
      exact (hbound d a i hi).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount hProd) hw.le)
    have hpos : 0 < w * C := mul_pos hw hC
    have hAlloc := sourcedBBF_allocation_sum_le_of_distinguished
      (fun a => f d a / (w * C)) (fun i => Λ * u (d i)) (fun i => v (d i)) P
      (fun _ => mul_nonneg hΛ (hu _)) (fun _ => hv _) hP
      (fun a i hi => (div_le_iff₀ hpos).2 (by
        rw [mul_comm _ (w * C)]
        exact hterm a i hi))
    rw [← Finset.sum_div] at hAlloc
    rw [mul_comm]
    exact (div_le_iff₀ hpos).1 hAlloc
  have hFsum (i : Fin n) : (∑ d : Fin n → Fin cap, F i d) ≤ ∑ t, v t := by
    let R (j : Fin n) (t : Fin cap) := if j = i then v t else W t
    have hR (d : Fin n → Fin cap) : (∏ j, R j (d j)) = F i d := by
      let f (j : Fin n) := R j (d j)
      have hp : (∏ j : {j : Fin n // j ≠ i}, f j.val) =
          ∏ j ∈ Finset.univ.erase i, f j :=
        (Finset.prod_subtype _ (fun j => by simp) f).symm
      change (∏ j, f j) = _
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), ← hp]
      simp only [f, R, F, ite_true]
      congr 1
      exact Finset.prod_congr rfl fun j _ => ite_eq_right j.property
    simp_rw [← hR]
    rw [← Fintype.prod_sum R, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi : (∑ t, R i t) = ∑ t, v t := by simp only [R, ite_true]
    rw [hi]
    refine mul_le_of_le_one_right (Finset.sum_nonneg (fun t _ => hv t)) ?_
    calc
      _ ≤ ∏ _ ∈ Finset.univ.erase i, (1 : ℝ) := Finset.prod_le_prod₀
        (fun j hj => by simpa only [R, ite_eq_right (Finset.ne_of_mem_erase hj)] using
          Finset.sum_nonneg (fun t _ => hW t))
        (fun j hj => by simpa only [R, ite_eq_right (Finset.ne_of_mem_erase hj)] using hWsmall)
      _ = _ := Finset.prod_const_one
  calc
    _ ≤ ∑ d, (w * C) * ∑ i, F i d := Finset.sum_le_sum fun d _ => hfin d
    _ = (w * C) * ∑ i, ∑ d, F i d := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (w * C) * ∑ _ : Fin n, ∑ i, v i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hFsum i) (mul_nonneg hw.le hC.le)
    _ = _ := by simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The branching part of the one-shell comparison sums over all positive
connected orders of arity at least two. -/
theorem sourcedMixedPinned_branching_series_le_of_order_bounds
    (w V : ℝ) (hw : 0 ≤ w) (hV : 0 ≤ V) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hbound : ∀ k,
      let n : ℕ := k + 2
      f k ≤ w * (4 / ((n : ℝ) * (n - 1 : ℕ)) * (1 / 2 : ℝ) ^ n) * ((n : ℝ) * V)) :
    Summable f ∧ (∑' k, f k) ≤ 2 * w * V := by
  let M (k : ℕ) := (w * V) * (1 / 2 : ℝ) ^ k
  have hM : HasSum M (2 * w * V) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (w * V)
    convert h using 1
    norm_num
    ring
  have hterm (k : ℕ) : f k ≤ M k := by
    let n : ℕ := k + 2
    have hn : 0 < (n : ℝ) := by dsimp only [n]; positivity
    have hn' : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have hnum : 4 / ((n : ℝ) * (n - 1 : ℕ)) * n ≤ 4 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    refine (hbound k).trans ?_
    change w * (4 / ((n : ℝ) * (n - 1 : ℕ)) * (1 / 2 : ℝ) ^ n) * ((n : ℝ) * V) ≤ M k
    have hpow : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := pow_add _ _ _
    rw [hpow]
    calc
      _ = (4 / ((n : ℝ) * (n - 1 : ℕ)) * n) * ((w * V) * (1 / 2 : ℝ) ^ k / 4) := by ring
      _ ≤ 4 * ((w * V) * (1 / 2 : ℝ) ^ k / 4) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = M k := by dsimp only [M]; ring
  have hf' := hM.summable.of_nonneg_of_le hf hterm
  exact ⟨hf', (hf'.tsum_le_tsum hterm hM.summable).trans_eq hM.tsum_eq⟩

end TiltedIsing.Impl.RG
