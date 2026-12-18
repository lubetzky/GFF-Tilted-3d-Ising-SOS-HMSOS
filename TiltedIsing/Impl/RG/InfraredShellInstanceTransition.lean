-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceInverse
import Mathlib.Tactic

/-! # Factorial-square bounds for the smooth transition

This is the scalar profile used by the concrete cutoff at §5.4.1 [`sec:infrared-scales`].
-/

public section
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Scalar Gevrey bounds for a product, with a fixed exponential loss. -/
theorem shellScalar_product_gevrey_bound (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hfj : ∀ n x, ‖iteratedDeriv n f x‖ ≤ A*B^n*(n.factorial : ℝ)^2)
    (hgj : ∀ n x, ‖iteratedDeriv n g x‖ ≤ C*D^n*(n.factorial : ℝ)^2) :
    ∀ n x, ‖iteratedDeriv n (f*g) x‖ ≤
      (A*C)*(2*max B D)^n*(n.factorial : ℝ)^2 := by
  intro n x
  have hM : 0 < max B D := hB.trans_le (le_max_left _ _)
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖(n.choose i : ℝ)*iteratedDeriv i f x*iteratedDeriv (n-i) g x‖ ≤
        (A*C)*(max B D)^n*(n.factorial : ℝ)^2 := by
    have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hfac := infraredJet_factorialTerm_le n 0 i 0 hin (le_refl 0)
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero] at hfac
    rw [norm_mul, norm_mul, Real.norm_natCast]
    calc
      _ ≤ (n.choose i : ℝ)*(A*(max B D)^i*(i.factorial : ℝ)^2)*
          (C*(max B D)^(n-i)*((n-i).factorial : ℝ)^2) := by
        gcongr
        · exact (hfj i x).trans (by gcongr; exact le_max_left _ _)
        · exact (hgj (n-i) x).trans (by gcongr; exact le_max_right _ _)
      _ = (A*C)*(max B D)^n*((n.choose i : ℝ)*(i.factorial : ℝ)^2*((n-i).factorial : ℝ)^2) := by
        have hpown : (max B D)^n = (max B D)^i*(max B D)^(n-i) := by
          rw [← pow_add, Nat.add_sub_of_le hin]
        rw [hpown]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  apply (Finset.sum_le_sum hterm).trans
  have hpow : ∀ j : ℕ, j+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => calc
        j+1+1 ≤ 2*(j+1) := by omega
        _ ≤ 2*2^j := Nat.mul_le_mul_left 2 ih
        _ = 2^(j+1) := by rw [pow_succ]; ring
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    _ ≤ (2:ℝ)^n*((A*C)*(max B D)^n*(n.factorial : ℝ)^2) := by
      gcongr
      exact_mod_cast hpow n
    _ = _ := by rw [mul_pow]; ring

/-- The transition denominator is uniformly separated from zero. -/
theorem shellTransition_denom_lower (x : ℝ) :
    Real.exp (-2) ≤ ‖expNegInvGlue x + expNegInvGlue (1-x)‖ := by
  have he : expNegInvGlue (1/2 : ℝ) = Real.exp (-2) := by norm_num [expNegInvGlue]
  rw [Real.norm_eq_abs, abs_of_pos (Real.smoothTransition.pos_denom x)]
  rcases le_or_gt (1/2 : ℝ) x with hx | hx
  · have := expNegInvGlue.monotone hx
    rw [he] at this
    linarith [expNegInvGlue.nonneg (1-x)]
  · have := expNegInvGlue.monotone (show (1/2:ℝ) ≤ 1-x by linarith)
    rw [he] at this
    linarith [expNegInvGlue.nonneg x]

/-- The actual scalar smooth transition has uniform factorial-square bounds. -/
theorem shellTransition_iteratedDeriv_gevrey_bound :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
      ∀ n x, ‖iteratedDeriv n Real.smoothTransition x‖ ≤ A*B^n*(n.factorial : ℝ)^2 := by
  let f : ℝ → ℝ := fun x => expNegInvGlue x + expNegInvGlue (1-x)
  have hsm : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hsm' : ContDiff ℝ ∞ (fun x : ℝ => expNegInvGlue (1-x)) :=
    hsm.comp (contDiff_const.sub contDiff_id)
  have hf : ContDiff ℝ ∞ f := hsm.add hsm'
  have hfj (n : ℕ) (x : ℝ) : ‖iteratedDeriv n f x‖ ≤ 2*9^n*(n.factorial : ℝ)^2 := by
    rw [show f = expNegInvGlue + (fun x => expNegInvGlue (1-x)) from rfl,
      iteratedDeriv_add (hsm.contDiffAt.of_le (by simp)) (hsm'.contDiffAt.of_le (by simp)),
      iteratedDeriv_comp_const_sub]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have ha := shellGlue_iteratedDeriv_gevrey_bound x n
    have hb := shellGlue_iteratedDeriv_gevrey_bound (1-x) n
    linarith
  let δ := Real.exp (-2)
  let R := 4*9*(1+δ⁻¹*2)
  have hδ : 0 < δ := Real.exp_pos _
  have hR : 0 < R := by dsimp [R]; positivity
  have hi : ContDiff ℝ ∞ (fun x => (f x)⁻¹) := hf.inv
    (fun x => norm_pos_iff.mp (hδ.trans_le (shellTransition_denom_lower x)))
  have hij := shellScalar_inverse_gevrey_bound f hf δ 2 9 hδ (by norm_num) (by norm_num)
    shellTransition_denom_lower hfj
  have hp := shellScalar_product_gevrey_bound expNegInvGlue (fun x => (f x)⁻¹)
    hsm hi 1 9 δ⁻¹ R (by norm_num) (by norm_num) (by positivity) hR
    (by intro n x; simpa using shellGlue_iteratedDeriv_gevrey_bound x n) hij
  refine ⟨δ⁻¹, 2*max 9 R, by positivity, ?_, ?_⟩
  · have := le_max_left (9:ℝ) R
    linarith
  · intro n x
    have he : expNegInvGlue * (fun x => (f x)⁻¹) = Real.smoothTransition := by
      funext y
      change expNegInvGlue y * (expNegInvGlue y + expNegInvGlue (1-y))⁻¹ =
        expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1-y))
      exact (div_eq_mul_inv _ _).symm
    rw [he] at hp
    simpa only [one_mul] using hp n x

end TiltedIsing.Impl.RG
