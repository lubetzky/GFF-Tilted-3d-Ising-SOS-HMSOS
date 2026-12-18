-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.QSeries.Chapter03

/-! # KSW: the Jacobi triple product for Mathlib's `jacobiTheta₂`

Bridge from the ported Jacobi triple product (`TiltedIsing.KSW.QSeries.PartI.Ch02.jacobiTripleProduct`,
ported from github.com/xiangyazi24/invitation-to-qseries-lean, Apache License 2.0) to
`jacobiTheta₂`: with `q = e^{πiτ}`, `z = e^{2πiw}` one has `jacobiTheta₂ w τ = ∑ zⁿ q^{n²}`. -/

@[expose] public section

namespace TiltedIsing.KSW.QSeries

open Complex Real

/-- `‖e^{πiτ}‖ < 1` for `0 < Im τ`. -/
theorem norm_exp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (π * I * τ).re = -(π * τ.im) := by simp
  rw [this, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

open PartI.Ch02 in
/-- Termwise identity `e^{2πinw + πin²τ} = (e^{2πiw})ⁿ (e^{πiτ})^{n²}`. -/
theorem jacobiTheta₂_term_eq_zpow (n : ℤ) (w τ : ℂ) :
    jacobiTheta₂_term n w τ = cexp (2 * π * I * w) ^ n * cexp (π * I * τ) ^ (n ^ 2) := by
  rw [jacobiTheta₂_term, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

open PartI.Ch02 in
/-- `jacobiTheta₂ w τ` is the bilateral series `jacobiInfiniteSeries` at `q = e^{πiτ}`,
`z = e^{2πiw}` (no hypothesis on `τ`: both sides are `tsum`s of the same terms). -/
theorem jacobiTheta₂_eq_jacobiInfiniteSeries (w τ : ℂ) :
    jacobiTheta₂ w τ = jacobiInfiniteSeries (cexp (π * I * τ)) (cexp (2 * π * I * w)) := by
  rw [jacobiTheta₂, jacobiInfiniteSeries]
  exact tsum_congr fun n => jacobiTheta₂_term_eq_zpow n w τ

open PartI.Ch02 in
/-- The Jacobi triple product for `jacobiTheta₂`, `0 < Im τ`. -/
theorem jacobiTheta₂_eq_jacobiInfiniteProduct (w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ w τ = jacobiInfiniteProduct (cexp (π * I * τ)) (cexp (2 * π * I * w)) := by
  have hq := norm_exp_pi_I_mul_lt_one hτ
  rw [jacobiTheta₂_eq_jacobiInfiniteSeries, jacobiTripleProduct _ _ hq (Complex.exp_ne_zero _)]

open PartI.Ch02 in
/-- Sign convention `1 − ξ q^{2m−1}`: for `‖q‖ < 1` and `ξ ≠ 0`,
`∑ₙ (−ξ)ⁿ q^{n²} = ∏_{m ≥ 1} (1 − q^{2m})(1 − ξ q^{2m−1})(1 − ξ⁻¹ q^{2m−1})`. -/
theorem jacobiInfiniteSeries_neg_eq_prod (q ξ : ℂ) (hq : ‖q‖ < 1) (hξ : ξ ≠ 0) :
    jacobiInfiniteSeries q (-ξ) =
      ∏' m : ℕ+, (1 - q ^ (2 * m.val)) * (1 - ξ * q ^ (2 * m.val - 1)) *
        (1 - ξ⁻¹ * q ^ (2 * m.val - 1)) := by
  rw [← jacobiTripleProduct q (-ξ) hq (neg_ne_zero.mpr hξ), jacobiInfiniteProduct]
  refine tprod_congr fun m => ?_
  simp [sub_eq_add_neg, inv_neg]

open PartI.Ch02 in
/-- The same in terms of `jacobiTheta₂`: with `q = e^{πiτ}`, `ξ = e^{2πiw}`, `0 < Im τ`,
`jacobiTheta₂ (w + 1/2) τ = ∏_{m ≥ 1} (1 − q^{2m})(1 − ξ q^{2m−1})(1 − ξ⁻¹ q^{2m−1})`. -/
theorem jacobiTheta₂_add_half_eq_prod (w τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ (w + 1 / 2) τ =
      ∏' m : ℕ+, (1 - cexp (π * I * τ) ^ (2 * m.val)) *
        (1 - cexp (2 * π * I * w) * cexp (π * I * τ) ^ (2 * m.val - 1)) *
        (1 - (cexp (2 * π * I * w))⁻¹ * cexp (π * I * τ) ^ (2 * m.val - 1)) := by
  have hq := norm_exp_pi_I_mul_lt_one hτ
  have h : cexp (2 * π * I * (w + 1 / 2)) = -cexp (2 * π * I * w) := by
    rw [mul_add, Complex.exp_add]
    have : cexp (2 * π * I * (1 / 2)) = -1 := by
      rw [show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]
    rw [this]; ring
  rw [jacobiTheta₂_eq_jacobiInfiniteSeries, h]
  exact jacobiInfiniteSeries_neg_eq_prod _ _ hq (Complex.exp_ne_zero _)

end TiltedIsing.KSW.QSeries
