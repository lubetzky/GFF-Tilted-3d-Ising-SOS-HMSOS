-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Evaluating absolutely convergent external-algebra power series

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. These Cauchy-product estimates retain noncommuting
external coefficients. They justify the exponential resummation, using
absolute convergence of the connected series rather than a formal
substitution without a convergence argument.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Powers of an absolutely summable coefficient sequence are still
absolutely summable, and their sums are the actual powers of the sum. -/
theorem firstSourceBanachSeries_pow {B : Type*} [NormedRing B] [CompleteSpace B]
    (f : PowerSeries B) (hf : Summable (fun n => ‖PowerSeries.coeff n f‖)) (r : ℕ) :
    Summable (fun n => ‖PowerSeries.coeff n (f^r)‖) ∧
      (∑' n, PowerSeries.coeff n (f^r)) = (∑' n, PowerSeries.coeff n f)^r := by
  induction r with
  | zero =>
    simp only [pow_zero,PowerSeries.coeff_one]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp_all),by simp⟩
  | succ r ih =>
    have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf ih.1
    have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf ih.1
    constructor
    · simpa only [pow_succ',PowerSeries.coeff_mul] using hs
    · rw [pow_succ',pow_succ']
      simp only [PowerSeries.coeff_mul]
      exact he.symm.trans (congrArg (fun z => (∑' n, PowerSeries.coeff n f)*z) ih.2)

/-- The absolute coefficient mass of a power is bounded by the power of
the absolute coefficient mass. -/
theorem firstSourceBanachSeries_pow_norm_le {B : Type*}
    [NormedRing B] [NormOneClass B] [CompleteSpace B]
    (f : PowerSeries B) (hf : Summable (fun n => ‖PowerSeries.coeff n f‖)) (r : ℕ) :
    (∑' n, ‖PowerSeries.coeff n (f^r)‖) ≤ (∑' n, ‖PowerSeries.coeff n f‖)^r := by
  induction r with
  | zero => simp only [pow_zero,PowerSeries.coeff_one,apply_ite norm,norm_one,norm_zero,
      tsum_ite_eq]; exact le_rfl
  | succ r ih =>
    have hr := (firstSourceBanachSeries_pow f hf r).1
    have hmajor := summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg hf hr (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    calc
      _ ≤ ∑' n, ∑ p ∈ Finset.antidiagonal n,
          ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 (f^r)‖ := by
        apply Summable.tsum_le_tsum _ (firstSourceBanachSeries_pow f hf (r+1)).1 hmajor
        intro n
        rw [pow_succ',PowerSeries.coeff_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => norm_mul_le _ _))
      _ = (∑' n, ‖PowerSeries.coeff n f‖) * (∑' n, ‖PowerSeries.coeff n (f^r)‖) :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (f := fun n => ‖PowerSeries.coeff n f‖) (g := fun n => ‖PowerSeries.coeff n (f^r)‖)
          (by simpa only [Real.norm_eq_abs,abs_norm] using hf)
          (by simpa only [Real.norm_eq_abs,abs_norm] using hr)).symm
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (tsum_nonneg (fun _ => norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- Every exponential Cauchy-product term is absolutely summable jointly
in the exponential order and the original activity order. -/
theorem firstSourceBanachSeries_exp_absolute {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (hf : Summable (fun n => ‖PowerSeries.coeff n f‖)) :
    Summable (fun p : ℕ × ℕ => ‖((p.1.factorial : ℂ)⁻¹) •
      PowerSeries.coeff p.2 (f^p.1)‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro r
    simpa only [norm_smul] using
      ((firstSourceBanachSeries_pow f hf r).1.mul_left ‖((r.factorial : ℂ)⁻¹)‖)
  · have hs := NormedSpace.expSeries_div_summable (∑' n, ‖PowerSeries.coeff n f‖)
    apply hs.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
    intro r
    simp only [norm_smul,tsum_mul_left,norm_inv,Complex.norm_natCast]
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (firstSourceBanachSeries_pow_norm_le f hf r)
      (inv_nonneg.mpr (Nat.cast_nonneg r.factorial))

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of the connected sum is the sum of the exponential
coefficient convolution. Both exchanges are justified by absolute
convergence in the full coefficient algebra. -/
theorem firstSourceBanachSeries_exp_tsum {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (hf : Summable (fun n => ‖PowerSeries.coeff n f‖)) :
    NormedSpace.exp (∑' n, PowerSeries.coeff n f) =
      ∑' n, ∑' r, ((r.factorial : ℂ)⁻¹) • PowerSeries.coeff n (f^r) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp_rw [← (firstSourceBanachSeries_pow f hf _).2]
  simp_rw [← tsum_const_smul'']
  exact (firstSourceBanachSeries_exp_absolute f hf).of_norm.tsum_comm.symm

end TiltedIsing.Impl.RG
