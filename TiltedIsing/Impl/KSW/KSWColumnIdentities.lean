-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWModelSymbol

/-! # KSW column identities

KSW Eqs. (66)–(67), for the model symbol `P̃(z,w) = β w⁻¹ (w−w₊)(w−w₋)` at `z = e^{iθ}`:
(66) `∫_T log|P̃(z,w)| = log|β| + log|w₊|` (Jensen's formula) and
(67) `∏_{wⁿ=ξ} P̃(z,w) = (−β w₊)ⁿ (1 − ξ w₊⁻ⁿ)(1 − ξ⁻¹ w₋ⁿ)`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Complex MeasureTheory Real Polynomial
open scoped Classical Matrix

noncomputable section

section Abstract

/-- Jensen's formula for `b w⁻¹ (w−p)(w−q)` on the unit circle, `‖q‖ ≤ 1 ≤ ‖p‖`. -/
theorem ksw_circleAverage_factor {b p q : ℂ} (hb : b ≠ 0) (hq : ‖q‖ ≤ 1) (hp : 1 ≤ ‖p‖) :
    circleAverage (fun w : ℂ => Real.log ‖b * w⁻¹ * ((w - p) * (w - q))‖) 0 1 =
      Real.log ‖b‖ + Real.log ‖p‖ := by
  have hcodisc : (fun w : ℂ => Real.log ‖b * w⁻¹ * ((w - p) * (w - q))‖)
      =ᶠ[Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)]
      (fun w : ℂ => Real.log ‖b‖ + (Real.log ‖w - p‖ + Real.log ‖w - q‖)) := by
    filter_upwards [compl_finite_mem_codiscreteWithin (s := Metric.sphere (0 : ℂ) |(1 : ℝ)|)
      (Set.toFinite ({p, q} : Set ℂ)),
      Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)] with w hw hws
    have h1 : ‖w‖ = 1 := by simpa using hws
    have hwp : w - p ≠ 0 := sub_ne_zero.2 (fun h => hw (by simp [h]))
    have hwq : w - q ≠ 0 := sub_ne_zero.2 (fun h => hw (by simp [h]))
    simp only [norm_mul, norm_inv, h1, inv_one, mul_one]
    rw [Real.log_mul (by simpa using hb) (by simpa using ⟨hwp, hwq⟩),
      Real.log_mul (by simpa using hwp) (by simpa using hwq)]
  have i1 : CircleIntegrable (fun w : ℂ => Real.log ‖w - p‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have i2 : CircleIntegrable (fun w : ℂ => Real.log ‖w - q‖) 0 1 := circleIntegrable_log_norm_sub_const 1
  have e1 := circleAverage_fun_add i1 i2
  have e2 := circleAverage_fun_add (circleIntegrable_const (Real.log ‖b‖) 0 1) (i1.add i2)
  have e3 : circleAverage (fun w : ℂ => Real.log ‖w - p‖) 0 1 = Real.log ‖p‖ := by
    rw [circleAverage_log_norm_sub_const_eq_posLog,
      Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hp)]
  have e4 : circleAverage (fun w : ℂ => Real.log ‖w - q‖) 0 1 = 0 := by
    rw [circleAverage_log_norm_sub_const_eq_posLog,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (norm_nonneg _)]; exact hq)]
  rw [circleAverage_congr_codiscreteWithin hcodisc one_ne_zero]
  have e2' : circleAverage (fun w : ℂ => Real.log ‖b‖ + (Real.log ‖w - p‖ + Real.log ‖w - q‖)) 0 1
      = Real.log ‖b‖ + circleAverage (fun w : ℂ => Real.log ‖w - p‖ + Real.log ‖w - q‖) 0 1 := by
    rw [circleAverage_const] at e2; exact e2
  rw [e2', e1, e3, e4]
  ring

/-- `∏_{i<n} (a − ζⁱ α) = aⁿ − ξ` for `αⁿ = ξ`, `ζ` a primitive `n`-th root of unity. -/
theorem ksw_prod_sub_roots {n : ℕ} (hn : 0 < n) {ζ α ξ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hα : α ^ n = ξ) (a : ℂ) : ∏ i ∈ Finset.range n, (a - ζ ^ i * α) = a ^ n - ξ := by
  have h := congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod hζ hn hα)
  simpa [Polynomial.eval_prod] using h.symm

/-- The product over the `n`-th roots of `ξ` of `b w⁻¹ (w−p)(w−q)`. -/
theorem ksw_prod_roots {n : ℕ} (hn : 0 < n) {ζ α ξ b p q : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hα : α ^ n = ξ) (hξ : ξ ≠ 0) (hp : p ≠ 0) :
    ∏ i ∈ Finset.range n, (b * (ζ ^ i * α)⁻¹ * ((ζ ^ i * α - p) * (ζ ^ i * α - q))) =
      (-b * p) ^ n * (1 - ξ * (p ^ n)⁻¹) * (1 - ξ⁻¹ * q ^ n) := by
  have hP := fun a => ksw_prod_sub_roots hn hζ hα a
  have hneg : ∀ a : ℂ, ∏ i ∈ Finset.range n, (ζ ^ i * α - a) = (-1) ^ n * (a ^ n - ξ) := by
    intro a
    calc ∏ i ∈ Finset.range n, (ζ ^ i * α - a)
        = ∏ i ∈ Finset.range n, ((-1) * (a - ζ ^ i * α)) :=
          Finset.prod_congr rfl (fun i _ => by ring)
      _ = (-1) ^ n * (a ^ n - ξ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hP a]
  have h0 : ∏ i ∈ Finset.range n, (ζ ^ i * α) = (-1) ^ n * (-ξ) := by
    have := hneg 0
    simpa [zero_pow hn.ne'] using this
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℂ) ^ n) ≠ 0 := by simp
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_inv_distrib, h0, hneg p, hneg q]
  rw [mul_pow, neg_pow b n]
  generalize ((-1 : ℂ) ^ n) = s at hs hs0 ⊢
  field_simp
  ring

end Abstract

section Column

variable {A : Hessian} {θ : ℝ}

/-- `P̃(e^{iθ},w) = β w⁻¹ (w−w₊)(w−w₋)` for `w ≠ 0` (Eq. (62)). -/
theorem ksw_symbol_factor (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    kswModelSymbol A (kswCirc θ) w =
      kswBeta A (kswCirc θ) * w⁻¹ * ((w - kswRootPlus A θ) * (w - kswRootMinus A θ)) := by
  have h := ksw_norm_beta_sq_eq hs hdet θ
  have hn : ((‖kswBeta A (kswCirc θ)‖ ^ 2 : ℝ) : ℂ) =
      kswBeta A (kswCirc θ) * (starRingEnd ℂ) (kswBeta A (kswCirc θ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hh : (starRingEnd ℂ) (kswBeta A (kswCirc θ)) * kswBeta A (kswCirc θ) =
      ((kswG A θ : ℂ) - kswDelta A θ) * ((kswG A θ : ℂ) + kswDelta A θ) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add] at this
    rw [mul_comm, ← hn]; exact this
  unfold kswModelSymbol
  rw [ksw_beta_inv_circ, ksw_gamma_circ, ksw_root_plus_eq, ksw_root_minus_eq]
  push_cast
  set β := kswBeta A (kswCirc θ)
  field_simp
  linear_combination hh

theorem ksw_root_plus_ne (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) : kswRootPlus A θ ≠ 0 := by
  have hδ := ksw_delta_nonneg (A := A) θ
  rw [ksw_root_plus_eq]
  refine div_ne_zero ?_ hβ
  exact_mod_cast (by linarith : (-(kswG A θ) - kswDelta A θ) ≠ 0)

theorem ksw_root_minus_ne (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) : kswRootMinus A θ ≠ 0 := by
  have hlt := ksw_delta_lt hs hdet hg hβ
  rw [ksw_root_minus_eq]
  refine div_ne_zero ?_ hβ
  exact_mod_cast (by linarith : (-(kswG A θ) + kswDelta A θ) ≠ 0)

/-- `−β(z) w₊(z) = G + δ > 0` on the circle. -/
theorem ksw_neg_beta_rootPlus (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    -(kswBeta A (kswCirc θ) * kswRootPlus A θ) = ((kswG A θ + kswDelta A θ : ℝ) : ℂ) := by
  rw [ksw_root_plus_eq]
  push_cast
  field_simp
  ring

/-- (66), circle-average form: `∮ log|P̃(e^{iθ},w)| = log|β| + log|w₊|` (Jensen). -/
theorem ksw_column_66 (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    circleAverage (fun w : ℂ => Real.log ‖kswModelSymbol A (kswCirc θ) w‖) 0 1 =
      Real.log ‖kswBeta A (kswCirc θ)‖ + Real.log ‖kswRootPlus A θ‖ := by
  have hn := ksw_root_norm hs hdet hg hβ
  rw [← ksw_circleAverage_factor hβ hn.1 hn.2]
  apply circleAverage_congr_sphere
  intro w hw
  have : w ≠ 0 := by
    rintro rfl
    simp at hw
  simp only [ksw_symbol_factor hs hdet hβ this]

/-- (66): `log|β| + log|w₊| = log (G+δ)`. -/
theorem ksw_column_66_value (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    Real.log ‖kswBeta A (kswCirc θ)‖ + Real.log ‖kswRootPlus A θ‖ =
      Real.log (kswG A θ + kswDelta A θ) := by
  have h := congrArg norm (ksw_neg_beta_rootPlus (A := A) hβ)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [ksw_delta_nonneg (A := A) θ])] at h
  rw [← h, Real.log_mul (by simpa using hβ)
    (by simpa using ksw_root_plus_ne hs hdet hg hβ)]

/-- (66), the form `∫₀¹ log|P̃(e^{2πir}, e^{2πis})| ds` over the unit interval. -/
theorem ksw_column_66_interval (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    ∫ s in (0 : ℝ)..1, Real.log ‖kswModelSymbol A (kswCirc θ) (kswCirc (2 * π * s))‖ =
      Real.log (kswG A θ + kswDelta A θ) := by
  have h := ksw_column_66 hs hdet hg hβ
  rw [ksw_column_66_value hs hdet hg hβ, circleAverage_def] at h
  have hc : kswCirc = fun φ : ℝ => circleMap 0 1 φ := by
    funext φ; simp [kswCirc, circleMap]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.log ‖kswModelSymbol A (kswCirc θ) (kswCirc x)‖)
    (by positivity : (2 * π) ≠ 0)]
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [← h, hc]
  simp [smul_eq_mul]

/-- (67): `∏_{i<n} P̃(e^{iθ}, ζⁱ α) = (G+δ)ⁿ (1 − ξ w₊⁻ⁿ)(1 − ξ⁻¹ w₋ⁿ)`, where `αⁿ = ξ ≠ 0` and
`ζ` is a primitive `n`-th root of unity, i.e. the product runs over the `n`-th roots of `ξ`
(`−β w₊ = G + δ > 0`). -/
theorem ksw_column_67 (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) {n : ℕ} (hn : 0 < n) {ζ α ξ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hα : α ^ n = ξ) (hξ : ξ ≠ 0) :
    ∏ i ∈ Finset.range n, kswModelSymbol A (kswCirc θ) (ζ ^ i * α) =
      ((kswG A θ + kswDelta A θ : ℝ) : ℂ) ^ n *
        (1 - ξ * (kswRootPlus A θ ^ n)⁻¹) * (1 - ξ⁻¹ * kswRootMinus A θ ^ n) := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hξ (by rw [← hα, zero_pow hn.ne'])
  have hw : ∀ i : ℕ, ζ ^ i * α ≠ 0 := fun i =>
    mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn.ne')) hα0
  rw [Finset.prod_congr rfl (fun i _ => ksw_symbol_factor hs hdet hβ (hw i)),
    ksw_prod_roots hn hζ hα hξ (ksw_root_plus_ne hs hdet hg hβ), neg_mul, ← ksw_neg_beta_rootPlus hβ]

/-- Hypotheses of the column identities for `A ∈ kswPDSet c B`: symmetry, `det ≥ 0`, `G > 0`. -/
theorem ksw_column_hyps {c B : ℝ} (hc : 0 < c) (hA : A ∈ kswPDSet c B) (θ : ℝ) :
    A 0 1 = A 1 0 ∧ 0 ≤ A.det ∧ 0 < kswG A θ :=
  ⟨hA.1, by nlinarith [ksw_pd_det hc hA, sq_nonneg c],
    lt_of_lt_of_le hc (ksw_G_bounds hc hA θ).1⟩

end Column

end

end TiltedIsing.KSWDraft

