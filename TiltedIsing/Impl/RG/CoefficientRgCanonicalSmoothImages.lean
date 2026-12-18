-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Summing the nonzero Fourier images -/

public section

namespace TiltedIsing.Impl.RG

private theorem summable_exp_neg_mul_sqrt_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * Real.sqrt |(n : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * Real.sqrt (n : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have hinv : Summable (fun n : ℕ => (24 / a ^ 4) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have h := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
      have h' := (summable_nat_add_iff 1).2 h
      simpa only [Nat.cast_add, Nat.cast_one] using h'.mul_left (24 / a ^ 4)
    apply hinv.of_nonneg_of_le (fun _ => Real.exp_nonneg _)
    intro n
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hpow := Real.pow_div_factorial_le_exp (a * Real.sqrt x) (by positivity) 4
    norm_num at hpow
    have heq : (a * Real.sqrt x) ^ 4 = a ^ 4 * x ^ 2 := by
      rw [mul_pow, show (Real.sqrt x) ^ 4 = ((Real.sqrt x) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hx.le]
    rw [Nat.cast_add, Nat.cast_one]
    change Real.exp (-a * Real.sqrt x) ≤ (24 / a ^ 4) * (1 / x ^ 2)
    rw [neg_mul, Real.exp_neg]
    calc
      _ ≤ ((a * Real.sqrt x) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = _ := by rw [heq]; field_simp
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hnat

/-- With a fixed lower bound on the stopped scale, the nonzero Fourier
images retain a stretched exponential in that scale. The constants
are independent of the stopping index and twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgSmoothImageEnvelope_tsum_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, c ≤ x →
      let r (n : Fin 2 → ℤ) := max |(n 0 : ℝ)| |(n 1 : ℝ)|
      let w (n : {n : Fin 2 → ℤ // n ≠ 0}) := Real.exp (-a * Real.sqrt (x * r n))
      Summable w ∧ (∑' n, w n) ≤ K * Real.exp (-(a / 2) * Real.sqrt x) := by
  let b := a / 4 * Real.sqrt c
  have hb : 0 < b := by dsimp [b]; positivity
  let g (z : ℤ) := Real.exp (-b * Real.sqrt |(z : ℝ)|)
  have hsg : Summable g := summable_exp_neg_mul_sqrt_abs_int hb
  have hg (z : ℤ) : 0 ≤ g z := Real.exp_nonneg _
  let p (n : Fin 2 → ℤ) := g (n 0) * g (n 1)
  have hsp : Summable p :=
    (finTwoArrowEquiv ℤ).summable_iff.mpr (hsg.mul_of_nonneg hsg hg hg)
  let K := 1 + ∑' n, p n
  have hK : 0 < K := by
    dsimp only [K]
    exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun n => mul_nonneg (hg _) (hg _))
  refine ⟨K, hK, ?_⟩
  intro x hx r w
  have hxl : 0 < x := hc.trans_le hx
  let F := Real.exp (-(a / 2) * Real.sqrt x)
  have hF : 0 ≤ F := Real.exp_nonneg _
  have hmajor (n : {n : Fin 2 → ℤ // n ≠ 0}) : w n ≤ F * p n := by
    have hr : 1 ≤ r n := by
      have hn : ∃ i : Fin 2, n.val i ≠ 0 := by
        by_contra! h
        exact n.property (funext h)
      obtain ⟨i, hi⟩ := hn
      have hcast : (1 : ℝ) ≤ |(n.val i : ℝ)| := by
        exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hi) : (1 : ℤ) ≤ |n.val i|)
      fin_cases i
      · exact hcast.trans (le_max_left _ _)
      · exact hcast.trans (le_max_right _ _)
    have h1 : 1 ≤ Real.sqrt (r n) := by simpa using Real.sqrt_le_sqrt hr
    have h0 := Real.sqrt_le_sqrt (show |(n.val 0 : ℝ)| ≤ r n from le_max_left _ _)
    have h2 := Real.sqrt_le_sqrt (show |(n.val 1 : ℝ)| ≤ r n from le_max_right _ _)
    have hcx := Real.sqrt_le_sqrt hx
    dsimp only [w, F, p, g]
    rw [← Real.exp_add, ← Real.exp_add, Real.sqrt_mul hxl.le]
    apply Real.exp_le_exp.mpr
    have hm1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
    have hm2 := mul_le_mul_of_nonneg_right hcx (Real.sqrt_nonneg (r n))
    have hm3 := mul_le_mul_of_nonneg_left (add_le_add h0 h2) (Real.sqrt_nonneg c)
    dsimp [b]
    nlinarith only [
      mul_le_mul_of_nonneg_left hm1 ha.le,
      mul_le_mul_of_nonneg_left hm2 ha.le,
      mul_le_mul_of_nonneg_left hm3 ha.le]
  have hsum := (hsp.subtype (fun n => n ≠ 0)).mul_left F
  have hw : Summable w := hsum.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hmajor
  refine ⟨hw, (hw.tsum_le_tsum hmajor hsum).trans ?_⟩
  rw [tsum_mul_left, mul_comm K]
  apply mul_le_mul_of_nonneg_left _ hF
  exact (hsp.tsum_subtype_le _ {n | n ≠ 0} (fun n => mul_nonneg (hg _) (hg _))).trans
    (le_add_of_nonneg_left zero_le_one)

end TiltedIsing.Impl.RG
