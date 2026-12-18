-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaTerm
public import TiltedIsing.Impl.KSW.QSeries.KSWJacobiBridge

/-! # KSW Lemma 6.5, part 5: the model sum as `2 log |ϑ₀₀ / G|`

For `0 < Im τ`, `ψ ∈ ℝ`, `φ₀ ∈ (0,1]`: with
`a_k = 2 log |1 − e^{−2πiψ} e^{2πiτ(φ₀+k)}|`, `b_k = 2 log |1 − e^{2πiψ} e^{2πiτ(k+1−φ₀)}|`,
`∑_k (a_k + b_k) = 2 (log |ϑ((φ₀ − 1/2) τ − ψ + 1/2 | τ)| − log |∏_{j≥1}(1 − e^{2πijτ})|)`,
from the Jacobi triple product (`jacobiTheta₂_add_half_eq_prod`, KSWJacobiBridge.lean). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Complex Set
open scoped Classical

noncomputable section

/-- `log ‖∏' (1 + f)‖ = ∑' log ‖1 + f‖` for absolutely summable `f` with `1 + f i ≠ 0`. -/
theorem ksw_log_norm_tprod {f : ℕ → ℂ} (hu : Summable fun i => ‖f i‖) (hf : ∀ i, 1 + f i ≠ 0) :
    Real.log ‖∏' i, (1 + f i)‖ = ∑' i, Real.log ‖1 + f i‖ := by
  have hmul : Multipliable fun i => 1 + f i := multipliable_one_add_of_summable hu
  have hpos : ∀ i, 0 < ‖1 + f i‖ := fun i => norm_pos_iff.mpr (hf i)
  have hs : Summable fun i => Real.log ‖1 + f i‖ := hu.summable_log_norm_one_add
  have h1 := Real.rexp_tsum_eq_tprod hpos hs
  rw [Multipliable.norm_tprod hmul, ← h1, Real.log_exp]

/-- `‖e^{2πiτ x}‖ = e^{−2π (Im τ) x}`. -/
theorem ksw_norm_exp_tau (τ : ℂ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ * x)‖ = Real.exp (-(2 * Real.pi * τ.im * x)) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im]

def kswModA (τ : ℂ) (ψ φ₀ : ℝ) (k : ℕ) : ℝ :=
  2 * Real.log ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * ψ)) *
    Complex.exp (2 * Real.pi * Complex.I * τ * ((φ₀ + k : ℝ) : ℂ))‖

def kswModB (τ : ℂ) (ψ φ₀ : ℝ) (k : ℕ) : ℝ :=
  2 * Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * ψ) *
    Complex.exp (2 * Real.pi * Complex.I * τ * ((k + 1 - φ₀ : ℝ) : ℂ))‖

theorem ksw_summable_geom_norm {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) (d : ℕ) :
    Summable fun k : ℕ => ‖c * q ^ (2 * k + d)‖ := by
  have h : Summable fun k : ℕ => (‖c‖ * ‖q‖ ^ d) * (‖q‖ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg q])).mul_left _
  refine h.congr (fun k => ?_)
  rw [norm_mul, norm_pow, pow_add, pow_mul]; ring

theorem ksw_model_sum {τ : ℂ} (hτ : 0 < τ.im) {ψ φ₀ : ℝ} (h0 : 0 < φ₀) (h1 : φ₀ ≤ 1)
    (hne : ¬ (φ₀ = 1 ∧ Complex.exp (2 * Real.pi * Complex.I * ψ) = 1)) :
    Summable (kswModA τ ψ φ₀) ∧ Summable (kswModB τ ψ φ₀) ∧
      ∑' k, (kswModA τ ψ φ₀ k + kswModB τ ψ φ₀ k) =
        2 * (Real.log ‖jacobiTheta₂ (((φ₀ : ℂ) - 1 / 2) * τ - ψ + 1 / 2) τ‖ -
          Real.log ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * τ))‖) ∧
      jacobiTheta₂ (((φ₀ : ℂ) - 1 / 2) * τ - ψ + 1 / 2) τ ≠ 0 ∧
      (∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * τ))) ≠ 0 := by
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ) with hq
  have hqn : ‖q‖ < 1 := TiltedIsing.KSW.QSeries.norm_exp_pi_I_mul_lt_one hτ
  set w : ℂ := -(ψ : ℂ) + ((φ₀ : ℂ) - 1 / 2) * τ with hw
  set ξt : ℂ := Complex.exp (2 * Real.pi * Complex.I * w) with hξt
  have hbr := TiltedIsing.KSW.QSeries.jacobiTheta₂_add_half_eq_prod w τ hτ
  have hz : ((φ₀ : ℂ) - 1 / 2) * τ - ψ + 1 / 2 = w + 1 / 2 := by rw [hw]; ring
  rw [hz, hbr]
  set f : ℕ → ℂ := fun m => (1 - q ^ (2 * m)) * (1 - ξt * q ^ (2 * m - 1)) *
    (1 - ξt⁻¹ * q ^ (2 * m - 1)) with hf
  have hpn : ∏' m : ℕ+, (1 - q ^ (2 * m.val)) * (1 - ξt * q ^ (2 * m.val - 1)) *
      (1 - ξt⁻¹ * q ^ (2 * m.val - 1)) = ∏' k : ℕ, f (k + 1) := tprod_pnat_eq_tprod_succ (f := f)
  rw [hpn]
  set u0 : ℕ → ℂ := fun k => -(q ^ (2 * (k + 1))) with hu0
  set u1 : ℕ → ℂ := fun k => -(ξt * q ^ (2 * k + 1)) with hu1
  set u2 : ℕ → ℂ := fun k => -(ξt⁻¹ * q ^ (2 * k + 1)) with hu2
  have hfk : ∀ k, f (k + 1) = (1 + u0 k) * (1 + u1 k) * (1 + u2 k) := by
    intro k
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    simp only [hf, hu0, hu1, hu2, this]; ring
  have E1 : ∀ k : ℕ, ξt * q ^ (2 * k + 1) = Complex.exp (-(2 * Real.pi * Complex.I * ψ)) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((φ₀ + k : ℝ) : ℂ)) := by
    intro k
    rw [hξt, hq, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [hw]; push_cast; ring
  have E2 : ∀ k : ℕ, ξt⁻¹ * q ^ (2 * k + 1) = Complex.exp (2 * Real.pi * Complex.I * ψ) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((k + 1 - φ₀ : ℝ) : ℂ)) := by
    intro k
    rw [hξt, ← Complex.exp_neg, hq, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [hw]; push_cast; ring
  have s0 : Summable fun k => ‖u0 k‖ := by
    refine (ksw_summable_geom_norm hqn (-1) 2).congr (fun k => ?_)
    simp only [hu0, norm_neg, neg_mul, one_mul, norm_neg]; ring_nf
  have s1 : Summable fun k => ‖u1 k‖ := by
    simpa [hu1] using ksw_summable_geom_norm hqn ξt 1
  have s2 : Summable fun k => ‖u2 k‖ := by
    simpa [hu2] using ksw_summable_geom_norm hqn ξt⁻¹ 1
  have hnormexp : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * ψ)‖ = 1 := by
    intro x
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  have hnormexp' : ‖Complex.exp (-(2 * Real.pi * Complex.I * ψ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
  have hn0 : ∀ k, 1 + u0 k ≠ 0 := by
    intro k h
    have : ‖q ^ (2 * (k + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqn (by omega)
    have h' : q ^ (2 * (k + 1)) = 1 := by simp only [hu0] at h; linear_combination -h
    rw [h', norm_one] at this; exact lt_irrefl _ this
  have hn1 : ∀ k, 1 + u1 k ≠ 0 := by
    intro k h
    have h' : ξt * q ^ (2 * k + 1) = 1 := by simp only [hu1] at h; linear_combination -h
    have := congrArg norm h'
    rw [E1, norm_mul, hnormexp', ksw_norm_exp_tau, norm_one, one_mul] at this
    have hlt : Real.exp (-(2 * Real.pi * τ.im * (φ₀ + k : ℝ))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < 2 * Real.pi * τ.im * (φ₀ + k : ℝ) := by positivity
      linarith
    linarith
  have hn2 : ∀ k, 1 + u2 k ≠ 0 := by
    intro k h
    have h' : ξt⁻¹ * q ^ (2 * k + 1) = 1 := by simp only [hu2] at h; linear_combination -h
    rw [E2] at h'
    by_cases hk : 0 < (k + 1 - φ₀ : ℝ)
    · have := congrArg norm h'
      rw [norm_mul, hnormexp 0, ksw_norm_exp_tau, norm_one, one_mul] at this
      have hlt : Real.exp (-(2 * Real.pi * τ.im * (k + 1 - φ₀ : ℝ))) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < 2 * Real.pi * τ.im * (k + 1 - φ₀ : ℝ) := by positivity
        linarith
      linarith
    · have hk0 : k = 0 ∧ φ₀ = 1 := by
        push_neg at hk
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk' : (k : ℝ) = 0 := by linarith
        exact ⟨by exact_mod_cast hk', by linarith⟩
      obtain ⟨rfl, rfl⟩ := hk0
      apply hne ⟨rfl, ?_⟩
      simpa using h'
  have m0 := multipliable_one_add_of_summable s0
  have m1 := multipliable_one_add_of_summable s1
  have m2 := multipliable_one_add_of_summable s2
  have hsplit : ∏' k : ℕ, f (k + 1) = (∏' k, (1 + u0 k)) * (∏' k, (1 + u1 k)) * ∏' k, (1 + u2 k) := by
    simp only [hfk]
    rw [Multipliable.tprod_mul (m0.mul m1) m2, Multipliable.tprod_mul m0 m1]
  have p0 : ∏' k, (1 + u0 k) ≠ 0 := tprod_one_add_ne_zero_of_summable hn0 s0
  have p1 : ∏' k, (1 + u1 k) ≠ 0 := tprod_one_add_ne_zero_of_summable hn1 s1
  have p2 : ∏' k, (1 + u2 k) ≠ 0 := tprod_one_add_ne_zero_of_summable hn2 s2
  have l0 := ksw_log_norm_tprod s0 hn0
  have l1 := ksw_log_norm_tprod s1 hn1
  have l2 := ksw_log_norm_tprod s2 hn2
  have hG : ∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * τ)) =
      ∏' k, (1 + u0 k) := by
    refine tprod_congr (fun j => ?_)
    simp only [hu0, hq]
    rw [← Complex.exp_nat_mul]
    rw [sub_eq_add_neg]; congr 2; push_cast; ring
  have a1 : ∀ k, Real.log ‖1 + u1 k‖ = kswModA τ ψ φ₀ k / 2 := by
    intro k; simp only [hu1, kswModA, E1]; rw [← sub_eq_add_neg]; ring
  have b1 : ∀ k, Real.log ‖1 + u2 k‖ = kswModB τ ψ φ₀ k / 2 := by
    intro k; simp only [hu2, kswModB, E2]; rw [← sub_eq_add_neg]; ring
  have sa : Summable fun k => Real.log ‖1 + u1 k‖ := s1.summable_log_norm_one_add
  have sb : Summable fun k => Real.log ‖1 + u2 k‖ := s2.summable_log_norm_one_add
  have hA : Summable (kswModA τ ψ φ₀) := by
    have := sa.mul_left 2
    refine this.congr (fun k => ?_); rw [a1]; ring
  have hB : Summable (kswModB τ ψ φ₀) := by
    have := sb.mul_left 2
    refine this.congr (fun k => ?_); rw [b1]; ring
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  rotate_left
  · rw [hsplit]; exact mul_ne_zero (mul_ne_zero p0 p1) p2
  · rw [hG]; exact p0
  rw [hsplit, hG, norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 p0) (norm_ne_zero_iff.2 p1)) (norm_ne_zero_iff.2 p2),
    Real.log_mul (norm_ne_zero_iff.2 p0) (norm_ne_zero_iff.2 p1), l0, l1, l2]
  rw [Summable.tsum_add hA hB]
  have e1 : ∑' k, kswModA τ ψ φ₀ k = 2 * ∑' k, Real.log ‖1 + u1 k‖ := by
    rw [← tsum_mul_left]; refine tsum_congr (fun k => ?_); rw [a1]; ring
  have e2 : ∑' k, kswModB τ ψ φ₀ k = 2 * ∑' k, Real.log ‖1 + u2 k‖ := by
    rw [← tsum_mul_left]; refine tsum_congr (fun k => ?_); rw [b1]; ring
  rw [e1, e2]; ring

end

end TiltedIsing.KSWDraft
