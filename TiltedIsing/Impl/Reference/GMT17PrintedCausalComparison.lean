-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalRatioInduction
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # From fixed-ratio readouts to the outgoing causal comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem feedback_memory_le (j : ℕ) :
    (∑ k ∈ Finset.range j, memory (3 / 4) j k * memory (1 / 2) k 0) ≤
      (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ * memory (1 / 2) j 0 := by
  let a : ℝ := (2 : ℝ)^(-(3 / 4 : ℝ))
  let b : ℝ := (2 : ℝ)^(-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hm (k : ℕ) : memory (3 / 4) j k * memory (1 / 2) k 0 = a ^ (j - k) * b ^ k := by
    unfold memory a b
    rw [Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiv : a / b = (2 : ℝ)^(-(1 / 4 : ℝ)) := by
    dsimp only [a, b]
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpow : b ^ j = memory (1 / 2) j 0 := by
    unfold b memory
    rw [Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  simp_rw [hm]
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * b ^ k := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ (1 - a / b)⁻¹ * b ^ j := criticalBeta_memory_sum_le ha.le hb hab j
    _ = _ := by rw [hdiv, hpow]

/-- Convert the complex quartic estimate to the actual real beta,
retaining the entire raw quartic in its own outgoing divisor. -/
private theorem realBeta_sub_le_of_rawAndRatio
    (L : ℂ) (ell T N u : ℝ) (j : ℕ) {e Q M A : ℝ}
    (he : 0 ≤ e) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hT : |T| ≤ 1 / 2) (hN : |N| ≤ 1 / 2)
    (hraw : ‖L - (ell : ℂ) / 4‖ ≤ Q * e^2 * memory (1 / 2) j 0)
    (hsize : ‖(ell : ℂ) / 4‖ ≤ M * e)
    (hratio : |T - N| ≤ 2 * A * e * memory (1 / 2) j 0) :
    |(L.re / (1 + T)^2 - u) - (ell / (1 + N)^2 - 4 * u) / 4| ≤
      (4 * Q + 32 * M * A) * e^2 * memory (1 / 2) j 0 := by
  have hb := printedPrepared_quarticComparison_of_rawAndRatio (2 * L) (ell : ℂ) (T : ℂ)
    (N : ℂ) (4 * (u : ℂ)) j he hQ hM hA
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hT)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hN)
    (by simpa only [mul_comm (2 : ℂ) L, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using hraw)
    hsize (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hratio)
  have hreal (L : ℂ) (T u : ℝ) :
      (quarticIncrement L (T : ℂ) (u : ℂ)).re = L.re / (1 + T)^2 - u := by
    unfold quarticIncrement
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.sub_re,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  have hleft : quarticIncrement (2 * L) (T : ℂ) (4 * (u : ℂ) / 2) / 2 =
      quarticIncrement L (T : ℂ) (u : ℂ) := by
    unfold quarticIncrement
    simp only [div_eq_mul_inv]
    ring
  rw [hleft] at hb
  have hnative : (quarticIncrement (ell : ℂ) (N : ℂ) (4 * (u : ℂ)) / 4).re =
      (ell / (1 + N)^2 - 4 * u) / 4 := by
    have hcast : (4 : ℂ) * (u : ℂ) = ((4 * u : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    change (quarticIncrement (ell : ℂ) (N : ℂ) ((4 * u : ℝ) : ℂ) / ((4 : ℝ) : ℂ)).re = _
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, hreal]
    simp [div_eq_mul_inv]
  have h := (Complex.abs_re_le_norm _).trans hb
  rwa [Complex.sub_re, hreal, hnative] at h

/-- The scalar feedback closes all native guards. After that induction,
the same memory bound pays for pre-division Taylor quartic variation.
The result applies to any constructed printed prefix on the specified
quartics, including a flat prefix or a measured trajectory. -/
theorem printedCausalComparison_of_readoutBounds
    (D : AdaptedInfraredCutoffData) (u : ℕ → ℝ) (J : ℕ) (ell z : ℕ → ℝ)
    {e g A C Q K M : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hg : 0 < g) (hg₁ : g ≤ 1 / 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hsmall : 2 * A * e < g / 2)
    (hcontract : C * e^2 * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ ≤ 1 / 2)
    (hz : z 0 = 0)
    (hread : let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
      let feedback j := ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|
      (∀ k ≤ J + 1, |ρ k| ≤ g / 2) ∧
      ∀ j ≤ J, (∀ k ≤ j, |z k| < g) →
        |ρ (j + 1) - z (j + 1)| ≤ A * e * memory (1 / 2) j 0 + C * e^2 * feedback j ∧
        ‖canonicalReferenceRawQuartic D u z j - (ell (j + 1) : ℂ) / 4‖ ≤ Q * e^2 * memory (1 / 2) j 0 ∧
        ‖canonicalReferenceRawQuartic D u ρ j - canonicalReferenceRawQuartic D u z j‖ ≤
          K * e^2 * feedback j ∧
        ‖(ell (j + 1) : ℂ) / 4‖ ≤ M * e) :
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
    (∀ k ≤ J + 1, |z k| < g) ∧
    ∀ j ≤ J, |ρ (j + 1) - z (j + 1)| ≤ 2 * A * e * memory (1 / 2) j 0 ∧
      |((canonicalReferenceRawQuartic D u ρ j).re / (1 + ρ (j + 1))^2 - u j) -
        (ell (j + 1) / (1 + z (j + 1))^2 - 4 * u j) / 4| ≤
        (4 * (Q + 2 * K * A * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹) + 32 * M * A) *
          e^2 * memory (1 / 2) j 0 := by
  intro ρ
  let Dn := (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹
  have hDn : 0 ≤ Dn := by
    unfold Dn
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)))
  have hnorm (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := printedPrepared_causalRatioGuard_of_feedback (fun k => (ρ k : ℂ)) (fun k => (z k : ℂ)) J
    he hg hA hC hsmall hcontract (by simp only [hz, Complex.ofReal_zero])
    (fun k hk => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hread.1 k hk)
    (fun j hj hguard => by
      simpa only [hnorm] using (hread.2 j hj fun k hk => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hguard k hk).1)
  simp only [Complex.norm_real, Real.norm_eq_abs, hnorm] at h
  refine ⟨fun k hk => (h k hk).1, ?_⟩
  intro j hj
  have hratio := (h j (hj.trans (Nat.le_succ _))).2 hj
  refine ⟨hratio, ?_⟩
  obtain ⟨_, hFixed, hVar, hSize⟩ := hread.2 j hj (fun k hk => (h k (hk.trans (hj.trans (Nat.le_succ _)))).1)
  have hsum : (∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|) ≤
      (2 * A * e) * (Dn * memory (1 / 2) j 0) := by
    calc
      _ ≤ ∑ k ∈ Finset.range j, (2 * A * e) * (memory (3 / 4) j k * memory (1 / 2) k 0) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (Finset.mem_range.mp hk).le.trans hj
        rw [show 2 * A * e * (memory (3 / 4) j k * memory (1 / 2) k 0) =
          memory (3 / 4) j k * (2 * A * e * memory (1 / 2) k 0) by ring]
        exact mul_le_mul_of_nonneg_left ((h k (hk'.trans (Nat.le_succ _))).2 hk') (Real.rpow_nonneg (by norm_num) _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (feedback_memory_le j) (by positivity)
  have hVar' : ‖canonicalReferenceRawQuartic D u ρ j - canonicalReferenceRawQuartic D u z j‖ ≤
      (2 * K * A * Dn) * e^2 * memory (1 / 2) j 0 := by
    have hm : 0 ≤ memory (1 / 2) j 0 := Real.rpow_nonneg (by norm_num) _
    calc
      _ ≤ K * e^2 * ((2 * A * e) * (Dn * memory (1 / 2) j 0)) := hVar.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = ((2 * K * A * Dn) * e^2 * memory (1 / 2) j 0) * e := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he₁
  have hraw : ‖canonicalReferenceRawQuartic D u ρ j - (ell (j + 1) : ℂ) / 4‖ ≤
      (Q + 2 * K * A * Dn) * e^2 * memory (1 / 2) j 0 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (canonicalReferenceRawQuartic D u z j) _).trans ?_
    exact (add_le_add hVar' hFixed).trans_eq (by ring)
  have hT : |ρ (j + 1)| ≤ 1 / 2 := (hread.1 _ (Nat.succ_le_succ hj)).trans ((half_le_self hg.le).trans hg₁)
  have hN : |z (j + 1)| ≤ 1 / 2 := ((h _ (Nat.succ_le_succ hj)).1.le.trans hg₁)
  exact realBeta_sub_le_of_rawAndRatio _ _ _ _ _ j he (by positivity) hM hA hT hN hraw hSize hratio

end TiltedIsing.Impl.Reference.GMT17Printed
