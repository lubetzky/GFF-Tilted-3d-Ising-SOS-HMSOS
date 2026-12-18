-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Selecting the limiting quartic of the printed flow -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Set
open scoped Topology

/-- The scalar clauses of GMT17 Proposition 10 suffice to select
a real trajectory with canonical limiting quartic (t). The
intermediate value argument uses the printed initial amplitude and
the quadratic error at shell zero. The exponent of the printed
convergence needs only to be nonnegative (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem referenceLimit_hitsCanonicalQuartic_of_printedScalarClauses
    (F : ℝ → ℝ) (w : ℝ → ℕ → ℝ) {r C θ : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hθ : 0 ≤ θ)
    (hF : AnalyticOnNhd ℝ F (Ioo (-r) r))
    (hInitial : ∀ a, |a| < r → w a 0 = -32 * (Real.exp a - 1))
    (hLimit : ∀ a, |a| < r → Tendsto (w a) atTop (𝓝 (F a)))
    (hError : ∀ a, |a| < r → ∀ j : ℕ,
      |w a j - F a| ≤ C * a ^ 2 * (2 : ℝ) ^ (-θ * (j : ℝ))) :
    ∃ e > (0 : ℝ), ∀ t, |t| ≤ e → ∃ a, |a| < r ∧ |a| ≤ |t| / 2 ∧ F a = 4 * t ∧
      Tendsto (fun j => w a j / 4) atTop (𝓝 t) ∧ ∀ j, |w a j / 4| ≤ (1 + C) * |t| := by
  let e := min r (min 1 (8 / C))
  have he : 0 < e := lt_min hr (lt_min one_pos (div_pos (by norm_num) hC))
  refine ⟨e,he,?_⟩
  intro t ht
  let d := |t| / 2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdEq : 2 * d = |t| := by dsimp only [d]; ring
  have hdr : d < r := by
    have h := ht.trans (min_le_left _ _ : e ≤ r)
    dsimp only [d]
    linarith
  have ht₁ : |t| ≤ 1 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith
  have hCd : C * d ≤ 8 := by
    have h := (le_div_iff₀ hC).mp (ht.trans ((min_le_right _ _).trans (min_le_right _ _)) :
      |t| ≤ 8 / C)
    dsimp only [d]
    nlinarith only [h,mul_nonneg hC.le (abs_nonneg t)]
  have hCd2 : C * d ^ 2 ≤ 8 * d := by nlinarith only [mul_le_mul_of_nonneg_right hCd hd]
  have hExp : (1 + d)⁻¹ ≤ 1 - d / 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (show 0 < 1 + d by positivity)).mpr
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hExpInv : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp d)
  have hNegExp : Real.exp (-d) ≤ 1 - d / 2 := hExpInv.trans hExp
  have h0 (a : ℝ) (ha : |a| < r) : |w a 0 - F a| ≤ C * a^2 := by
    simpa only [Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] using hError a ha 0
  have hRight : F d ≤ -4 * |t| := by
    have h := (abs_le.mp (h0 d (by rwa [abs_of_nonneg hd]))).1
    rw [hInitial d (by rwa [abs_of_nonneg hd])] at h
    have hexp := Real.add_one_le_exp d
    rw [← hdEq]
    nlinarith only [h,hexp,hCd2,hd]
  have hLeft : 4 * |t| ≤ F (-d) := by
    have ha : |(-d)| < r := by rwa [abs_neg,abs_of_nonneg hd]
    have h := (abs_le.mp (h0 (-d) ha)).2
    rw [hInitial (-d) ha] at h
    rw [← hdEq]
    nlinarith only [h,hNegExp,hCd2]
  have hcont : ContinuousOn F (Icc (-d) d) :=
    hF.continuousOn.mono (fun a ha => ⟨(neg_lt_neg hdr).trans_le ha.1,ha.2.trans_lt hdr⟩)
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc' (by linarith : -d ≤ d) hcont
    (show 4 * t ∈ Icc (F d) (F (-d)) from
      ⟨hRight.trans (by linarith [neg_abs_le t]),(by linarith [le_abs_self t] : 4 * t ≤ 4 * |t|).trans hLeft⟩)
  have ha' : |a| ≤ d := abs_le.mpr ha
  refine ⟨a,ha'.trans_lt hdr,ha',heq,?_,?_⟩
  · simpa only [heq,mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
      (hLimit a (ha'.trans_lt hdr)).div_const 4
  · intro j
    have hrate : (2 : ℝ) ^ (-θ * (j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg j))
    have hdiff := (hError a (ha'.trans_lt hdr) j).trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ C * a^2) hrate)
    have ha₁ : |a| ≤ 1 := ha'.trans hd₁
    have hat : |a| ≤ |t| := ha'.trans (by dsimp only [d]; linarith [abs_nonneg t])
    have hasq : a^2 ≤ |t| := by
      rw [← sq_abs]
      exact (by nlinarith only [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr ha₁)] :
        |a|^2 ≤ |a|).trans hat
    have hsum : |w a j| ≤ C * |t| + 4 * |t| := by
      calc
        _ = |w a j - F a + F a| := by rw [sub_add_cancel]
        _ ≤ |w a j - F a| + |F a| := abs_add_le _ _
        _ ≤ C * |t| + 4 * |t| := add_le_add
          (hdiff.trans (mul_le_mul_of_nonneg_left hasq hC.le)) (by rw [heq,abs_mul]; norm_num)
    rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)),div_le_iff₀ (by norm_num : 0 < (4 : ℝ))]
    nlinarith only [hsum,mul_nonneg hC.le (abs_nonneg t)]

end TiltedIsing.Impl.RG.Packet3
