-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourcePathInequality
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingPropagation
import Mathlib.Tactic

/-! # Winding in the scale units of the native source-word budget -/

public section

namespace TiltedIsing.Impl.RG

/-- The source-word growth and the inverse infrared scale in the
absolute sourced chart combine into the geometric factor ( (7/3)^j ). -/
theorem infraredScale_nativeSourceGrowth (D : InfraredShellData) (j : ℕ) :
    (7 / 6 : ℝ) ^ j / infraredScale D j = (7 / 3 : ℝ) ^ j / infraredScale D 0 := by
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  have h := infraredScale_eq_pow_mul D (Nat.zero_le j)
  simp only [Nat.sub_zero] at h
  rw [h]
  have hpow : (7 / 3 : ℝ) ^ j = (7 / 6 : ℝ) ^ j * 2 ^ j := by
    rw [← mul_pow]
    norm_num
  rw [hpow]
  field_simp
  <;> ring

/-- Compare chart errors in the native word-budget units. The incoming
response bound of eight becomes at most four in these units, so the
winding summation uses the loss exponent two of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem sourcedChartHistory_scaledFiniteSize_le_of_step
    (lo c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K ≥ 0, ∀ (D : InfraredShellData) (N B : ℝ) (hB : 0 ≤ B)
      (err : ℕ → ℝ) (J : ℕ),
    (∀ j, 0 ≤ err j) →
    err 0 ≤ B * Real.exp (-c * Real.sqrt (N * infraredScale D 0)) →
    (∀ j < J, err (j + 1) ≤ 8 * err j + (7 / 3 : ℝ) ^ (j + 1) *
      (B * Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1))))) →
    ∀ j ≤ J, lo ≤ N * infraredScale D j →
      err j ≤ (7 / 3 : ℝ) ^ j * (B * K * Real.exp (-c' * Real.sqrt (N * infraredScale D j))) := by
  obtain ⟨K, hK⟩ := finiteVolumeWinding_history_le_of_step lo 2 c c' hlo hc' hcc'
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro D N B hB err J hErr hInit hStep j hj hStop
  let e k := if k ≤ J then err k / (7 / 3 : ℝ) ^ k else 0
  have hPos (k : ℕ) : 0 < (7 / 3 : ℝ) ^ k := pow_pos (by norm_num) _
  have hZero : e 0 ≤ B * Real.exp (-c * Real.sqrt (N * infraredScale D 0)) := by
    simpa only [e, ite_eq_left (Nat.zero_le J), pow_zero, div_one] using hInit
  have hShell (k : ℕ) :
      N * infraredScale D (k + 1) * Real.exp (Real.log 2) = N * infraredScale D k := by
    rw [infraredScale_succ, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    ring
  have hRec (k : ℕ) : e (k + 1) ≤ Real.exp (2 * Real.log 2) * e k +
      B * Real.exp (-c * Real.sqrt (N * infraredScale D (k + 1))) := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    by_cases hk : k + 1 ≤ J
    · simp only [e, ite_eq_left hk, ite_eq_left ((Nat.le_succ k).trans hk)]
      apply (div_le_iff₀ (hPos (k + 1))).2
      refine (hStep k (Nat.lt_of_succ_le hk)).trans ?_
      rw [add_mul, pow_succ]
      field_simp
      norm_num
      linarith only [hErr k]
    · simp only [e, ite_eq_right hk]
      split
      · exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (hErr k) (hPos k).le))
          (mul_nonneg hB (Real.exp_pos _).le)
      · simpa only [mul_zero, zero_add] using mul_nonneg hB (Real.exp_pos (-c *
          Real.sqrt (N * infraredScale D (k + 1)))).le
  have h := hK (fun k => N * infraredScale D k) e B hB hShell hZero hRec j hStop
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left K 0) hB) (Real.exp_pos _).le)
  rw [show e j = err j / (7 / 3 : ℝ) ^ j from ite_eq_left hj] at h'
  exact (div_le_iff₀ (hPos j)).mp h' |>.trans_eq (mul_comm _ _)

end TiltedIsing.Impl.RG
