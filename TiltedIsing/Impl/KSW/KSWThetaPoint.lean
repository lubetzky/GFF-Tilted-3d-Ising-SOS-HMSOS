-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaModel
public import TiltedIsing.Impl.KSW.KSWThetaLattice
public import TiltedIsing.External.Defs.KSWShape

/-! # KSW Lemma 6.5, part 7: pointwise comparison of the column function with the model -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

theorem ksw_circ_conj (θ : ℝ) : (starRingEnd ℂ) (kswCirc θ) = kswCirc (-θ) := by
  simp only [kswCirc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

theorem kswLam_conj (A : Hessian) :
    (starRingEnd ℂ) (kswLam A) = 2 * Real.pi * Complex.I * shape A := by
  unfold kswLam shape
  simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

theorem ksw_beta_circ_neg (A : Hessian) (θ : ℝ) :
    kswBeta A (kswCirc (-θ)) = (starRingEnd ℂ) (kswBeta A (kswCirc θ)) := by
  unfold kswBeta
  rw [← ksw_circ_conj]
  simp only [map_add, map_neg, map_mul, map_sub, map_one, Complex.conj_ofReal]

theorem kswU_neg (A : Hessian) (θ : ℝ) : kswU A (-θ) = (starRingEnd ℂ) (kswU A θ) := by
  have hG : kswG A (-θ) = kswG A θ := by simp [kswG, Real.cos_neg]
  have hD : kswDelta A (-θ) = kswDelta A θ := by
    simp only [kswDelta, hG, ksw_beta_circ_neg, Complex.norm_conj]
  unfold kswU
  rw [hG, hD, ksw_beta_circ_neg]
  simp [map_div₀]

theorem ksw_circ_int (k : ℤ) : kswCirc (2 * Real.pi * k) = 1 := by
  simp only [kswCirc]
  have : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem ksw_dist_ne_zero {φ ψ : ℝ} (hd : 0 < kswDist φ ψ) (i j : ℤ) :
    ¬ (φ = i ∧ ψ = j) := by
  rintro ⟨rfl, rfl⟩
  simp only [kswDist, ksw_circ_int, sub_self, norm_zero] at hd
  simp at hd

theorem ksw_dist_le_three (φ ψ : ℝ) : kswDist φ ψ ≤ 3 := by
  have h1 : ‖kswCirc (2 * Real.pi * φ) - 1‖ ≤ 2 := by
    calc _ ≤ ‖kswCirc (2 * Real.pi * φ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [ksw_norm_circ]; norm_num
  have h2 : ‖kswCirc (2 * Real.pi * ψ) - 1‖ ≤ 2 := by
    calc _ ≤ ‖kswCirc (2 * Real.pi * ψ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [ksw_norm_circ]; norm_num
  unfold kswDist
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [norm_nonneg (kswCirc (2 * Real.pi * φ) - 1), norm_nonneg (kswCirc (2 * Real.pi * ψ) - 1)]

theorem ksw_dist_le_sum (φ ψ : ℝ) :
    kswDist φ ψ ≤ ‖kswCirc (2 * Real.pi * ψ) - 1‖ + ‖kswCirc (2 * Real.pi * φ) - 1‖ := by
  unfold kswDist
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · nlinarith [norm_nonneg (kswCirc (2 * Real.pi * φ) - 1), norm_nonneg (kswCirc (2 * Real.pi * ψ) - 1)]

theorem ksw_symbol_ne_zero {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B)
    {φ ψ r s : ℝ} {n : ℝ} (hn : 0 < n) (hd : 0 < kswDist φ ψ)
    (hr : ∃ i : ℤ, r * n = i + φ) (hs : ∃ j : ℤ, s * n = j + ψ)
    (hr1 : |r| ≤ 1 / 40) (hs1 : -(1 / 2) ≤ s) (hs2 : s < 1 / 2) :
    kswModelSymbol A (kswCirc (2 * Real.pi * r)) (kswCirc (2 * Real.pi * s)) ≠ 0 := by
  intro h0
  obtain ⟨hsym, hdet, -⟩ := ksw_column_hyps hc hA 0
  have hdp : 0 < A.det := lt_of_lt_of_le (by positivity) (ksw_pd_det hc hA)
  obtain ⟨ha0, ha1⟩ := ksw_pd_diag hA
  have hl := ksw_norm_symbol_lower hsym (lt_of_lt_of_le hc ha0) (lt_of_lt_of_le hc ha1) hdet
    (2 * Real.pi * r) (2 * Real.pi * s)
  rw [h0, norm_zero] at hl
  have hpos : 0 < 4 * (A.det / (A 0 0 + A 1 1)) := by
    have : 0 < A 0 0 + A 1 1 := by linarith [lt_of_lt_of_le hc ha0, lt_of_lt_of_le hc ha1]
    positivity
  have hsum : Real.sin (2 * Real.pi * r / 2) ^ 2 + Real.sin (2 * Real.pi * s / 2) ^ 2 ≤ 0 := by
    by_contra hcon; push_neg at hcon
    have := mul_pos hpos hcon
    linarith
  have hr0 : Real.sin (2 * Real.pi * r / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (2 * Real.pi * r / 2)), sq_nonneg (Real.sin (2 * Real.pi * s / 2))]
  have hs0 : Real.sin (2 * Real.pi * s / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (2 * Real.pi * r / 2)), sq_nonneg (Real.sin (2 * Real.pi * s / 2))]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hr0
  obtain ⟨l, hl'⟩ := Real.sin_eq_zero_iff.1 hs0
  have hrk : r = k := by
    have : (k : ℝ) * Real.pi = Real.pi * r := by rw [hk]; ring
    have := mul_right_cancel₀ Real.pi_pos.ne' (by linarith : (k : ℝ) * Real.pi = r * Real.pi)
    linarith
  have hsl : s = l := by
    have := mul_right_cancel₀ Real.pi_pos.ne' (by linarith : (l : ℝ) * Real.pi = s * Real.pi)
    linarith
  have hk0 : k = 0 := by
    rw [hrk, abs_le] at hr1
    have h1 : (k : ℝ) < 1 := by linarith [hr1.2]
    have h2 : (-1 : ℝ) < k := by linarith [hr1.1]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  have hl0 : l = 0 := by
    rw [hsl] at hs1 hs2
    have h1 : (l : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < l := by linarith
    have h1' : l < 1 := by exact_mod_cast h1
    have h2' : -1 < l := by exact_mod_cast h2
    omega
  subst hk0; subst hl0
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  rw [hrk] at hi; rw [hsl] at hj
  simp at hi hj
  exact ksw_dist_ne_zero hd (-i) (-j) ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem ksw_conj_exp_lam (A : Hessian) (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp (kswLam A * (t : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * shape A * (t : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, kswLam_conj, Complex.conj_ofReal]

theorem ksw_modA_norm (A : Hessian) (ψ t : ℝ) :
    ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * ψ)) *
      Complex.exp (2 * Real.pi * Complex.I * shape A * (t : ℂ))‖ =
    ‖1 - kswCirc (2 * Real.pi * ψ) * Complex.exp (kswLam A * (t : ℂ))‖ := by
  have e1 : (starRingEnd ℂ) (kswCirc (2 * Real.pi * ψ)) = Complex.exp (-(2 * Real.pi * Complex.I * ψ)) := by
    rw [ksw_circ_conj]; simp only [kswCirc]; congr 1; push_cast; ring
  conv_rhs => rw [← Complex.norm_conj]
  simp only [map_sub, map_one, map_mul, e1, ksw_conj_exp_lam]

theorem ksw_modB_norm (A : Hessian) (ψ t : ℝ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * ψ) *
      Complex.exp (2 * Real.pi * Complex.I * shape A * (t : ℂ))‖ =
    ‖1 - kswCirc (-(2 * Real.pi * ψ)) * Complex.exp (kswLam A * (t : ℂ))‖ := by
  have e1 : (starRingEnd ℂ) (kswCirc (-(2 * Real.pi * ψ))) = Complex.exp (2 * Real.pi * Complex.I * ψ) := by
    rw [ksw_circ_conj, neg_neg]; simp only [kswCirc]; congr 1; push_cast; ring
  conv_rhs => rw [← Complex.norm_conj]
  simp only [map_sub, map_one, map_mul, e1, ksw_conj_exp_lam]

theorem ksw_circ_add_int (θ : ℝ) (k : ℤ) : kswCirc (θ + 2 * Real.pi * k) = kswCirc θ := by
  simp only [kswCirc]
  rw [show ((θ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I = θ * Complex.I + k * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem ksw_dist_bound {φ ψ x : ℝ} (d : ℤ) (hx : x = φ + d) :
    kswDist φ ψ ≤ ‖kswCirc (2 * Real.pi * ψ) - 1‖ + 2 * Real.pi * |x| := by
  refine (ksw_dist_le_sum φ ψ).trans ?_
  have h1 : kswCirc (2 * Real.pi * φ) = kswCirc (2 * Real.pi * x) := by
    rw [hx, mul_add, ksw_circ_add_int]
  have h2 := ksw_circ_sub_one_le (2 * Real.pi * x)
  rw [← h1] at h2
  have h3 : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  linarith

end

end TiltedIsing.KSWDraft
