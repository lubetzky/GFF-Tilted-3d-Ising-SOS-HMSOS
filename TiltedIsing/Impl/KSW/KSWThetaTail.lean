-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaG

/-! # KSW Lemma 6.5, part 9: decay of the model terms and tails -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

theorem ksw_abs_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : |2 * Real.log ‖1 - z‖| ≤ 4 * ‖z‖ := by
  have h0 := norm_nonneg z
  have hlow : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z; simp at this; linarith
  have hup : ‖1 - z‖ ≤ 1 + ‖z‖ := by
    have := norm_sub_le (1 : ℂ) z; simpa using this
  have hpos : 0 < ‖1 - z‖ := by linarith
  have h1 : Real.log ‖1 - z‖ ≤ ‖z‖ := by
    calc Real.log ‖1 - z‖ ≤ ‖1 - z‖ - 1 := Real.log_le_sub_one_of_pos hpos
      _ ≤ ‖z‖ := by linarith
  have h2 : -(2 * ‖z‖) ≤ Real.log ‖1 - z‖ := by
    have hp1 : 0 < 1 - ‖z‖ := by linarith
    have := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : (‖1 - z‖)⁻¹ ≤ (1 - ‖z‖)⁻¹ := inv_anti₀ hp1 hlow
    have h4 : (1 - ‖z‖)⁻¹ ≤ 1 + 2 * ‖z‖ := by
      rw [inv_le_iff_one_le_mul₀ hp1]; nlinarith
    linarith
  rw [abs_le]; constructor <;> linarith

theorem ksw_tail_bound {f : ℕ → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (K : ℕ)
    (hf : ∀ k, |f (K + k)| ≤ 4 * q ^ (K + k)) : |∑' k, f (K + k)| ≤ 4 * q ^ K / (1 - q) := by
  have hg : Summable fun k : ℕ => 4 * q ^ (K + k) := by
    have := (summable_geometric_of_lt_one hq0.le hq1).mul_left (4 * q ^ K)
    refine this.congr (fun k => ?_); rw [pow_add]; ring
  have hs : Summable fun k => |f (K + k)| := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hf hg
  calc |∑' k, f (K + k)| ≤ ∑' k, |f (K + k)| := by
        have := norm_tsum_le_tsum_norm (f := fun k => f (K + k)) hs
        simpa using this
    _ ≤ ∑' k : ℕ, 4 * q ^ (K + k) := Summable.tsum_le_tsum hf hs hg
    _ = 4 * q ^ K / (1 - q) := by
        have : ∀ k : ℕ, 4 * q ^ (K + k) = (4 * q ^ K) * q ^ k := fun k => by rw [pow_add]; ring
        simp_rw [this]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]; ring

theorem ksw_tau_im_lower {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) :
    c / B ≤ (shape A).im ∧ 0 < B := by
  have h11 := (ksw_pd_diag hA).2
  have h11B : A 1 1 ≤ B := (le_abs_self _).trans (hA.2.1 1 1)
  have hsqrt : c ≤ Real.sqrt A.det := Real.le_sqrt_of_sq_le (ksw_pd_det hc hA)
  have hB : 0 < B := lt_of_lt_of_le hc (h11.trans h11B)
  refine ⟨?_, hB⟩
  have : (shape A).im = Real.sqrt A.det / A 1 1 := by
    unfold shape
    rw [Complex.div_ofReal_im]
    simp
  rw [this]
  exact div_le_div₀ (by positivity) hsqrt (lt_of_lt_of_le hc h11) h11B

end

end TiltedIsing.KSWDraft
