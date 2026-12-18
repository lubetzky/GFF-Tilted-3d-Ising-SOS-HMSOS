-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceSymbol
public import TiltedIsing.Impl.Sector.FreeCentralSectorInputs
public import TiltedIsing.Impl.Transfer.FreeWeightUniform

import TiltedIsing.Impl.Transfer.FreeWeightUniformRemainder

/-! # Quadratic comparison at the free Fourier nodes -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Matrix

noncomputable section

private theorem normSq_smul_pair (a b : ℂ) (x y : ℝ) :
    Complex.normSq ((x : ℂ) * a + (y : ℂ) * b) =
      x ^ 2 * Complex.normSq a + y ^ 2 * Complex.normSq b +
        x * y * (Complex.normSq (a + b) - Complex.normSq a - Complex.normSq b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
  ring

/-- The Hessian used for KSW is the squared linearization in coordinates with
the second angular component reflected. In the original Fourier coordinates
the mixed entry has the opposite sign. -/
theorem freeSector_freeLinearPart_norm_sq (ρ : OpenDensitySimplex) (q : ℝ × ℝ) :
    let x : Fin 2 → ℝ := ![q.1, -q.2]
    ‖Transfer.freeLinearPart ρ q‖ ^ 2 = x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x) := by
  let b := freeWeights ρ 1
  let c := freeWeights ρ 2
  let U := (b : ℂ) * Transfer.freeFermiPhase ρ 0
  let V := (c : ℂ) * Transfer.freeFermiPhase ρ 1
  have hsum : U + V = -1 := by
    have hz := freeDispersion_freeWeights_zero ρ
    change 1 + U + V = 0 at hz
    linear_combination hz
  have hU : Complex.normSq U = b ^ 2 := by
    rw [← Complex.sq_norm]
    simp [U, Transfer.freeFermiPhase, sq_abs]
  have hV : Complex.normSq V = c ^ 2 := by
    rw [← Complex.sq_norm]
    simp [V, Transfer.freeFermiPhase, sq_abs]
  have hUV : Complex.normSq (U + V) = 1 := by rw [hsum]; simp
  have hlin : Transfer.freeLinearPart ρ q =
      Complex.I * ((q.1 : ℂ) * U + (q.2 : ℂ) * V) := by
    simp only [Transfer.freeLinearPart, U, V, b, c, Complex.ofReal_mul]
    ring
  rw [hlin, norm_mul, Complex.norm_I, one_mul, Complex.sq_norm, normSq_smul_pair, hU, hV, hUV]
  simp only [freeSectorNodeHessian, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  dsimp [b, c]
  ring

private theorem norm_freeLinearPart_le (ρ : OpenDensitySimplex) (q : ℝ × ℝ) :
    ‖Transfer.freeLinearPart ρ q‖ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * ‖q‖ := by
  unfold Transfer.freeLinearPart
  refine (norm_add_le _ _).trans ?_
  simp only [Transfer.freeFermiPhase, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Transfer.freeWeights_positive ρ 1), abs_of_pos (Transfer.freeWeights_positive ρ 2)]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le q)
    (Transfer.freeWeights_positive ρ 1).le)
    (mul_le_mul_of_nonneg_left (norm_snd_le q) (Transfer.freeWeights_positive ρ 2).le)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Near the positive free node the
squared norm differs from its quadratic comparison by a cubic error.
The coefficient only uses an upper bound on the sum of the moving weights. -/
theorem freeSector_dispersion_quadratic_error (ρ : OpenDensitySimplex) (q : ℝ × ℝ)
    (hq : ‖q‖ ≤ 1) {A : ℝ} (hA : freeWeights ρ 1 + freeWeights ρ 2 ≤ A) :
    let x : Fin 2 → ℝ := ![q.1, -q.2]
    |‖freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q)‖ ^ 2 -
      x ⬝ᵥ (freeSectorNodeHessian ρ *ᵥ x)| ≤ 3 * A ^ 2 * ‖q‖ ^ 3 := by
  let f := freeDispersion (freeWeights ρ) (freeFermiMomentum ρ + q)
  let l := Transfer.freeLinearPart ρ q
  let r := ‖q‖
  have hr : 0 ≤ r := norm_nonneg q
  have hAl : 0 ≤ A := (add_nonneg (Transfer.freeWeights_positive ρ 1).le
    (Transfer.freeWeights_positive ρ 2).le).trans hA
  have hdiff : ‖f - l‖ ≤ A * r ^ 2 :=
    (Transfer.freeDispersion_quadratic_remainder ρ q hq).trans
      (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  have hl : ‖l‖ ≤ A * r :=
    (norm_freeLinearPart_le ρ q).trans (mul_le_mul_of_nonneg_right hA hr)
  have hf : ‖f‖ ≤ 2 * A * r := calc
    _ ≤ ‖f - l‖ + ‖l‖ := by simpa only [sub_add_cancel] using norm_add_le (f - l) l
    _ ≤ A * r ^ 2 + A * r := add_le_add hdiff hl
    _ ≤ 2 * A * r := by
      have hpow : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hq)]
      linarith only [mul_le_mul_of_nonneg_left hpow hAl]
  dsimp only
  rw [← freeSector_freeLinearPart_norm_sq ρ q]
  change |‖f‖ ^ 2 - ‖l‖ ^ 2| ≤ _
  calc
    _ = |‖f‖ - ‖l‖| * (‖f‖ + ‖l‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg f) (norm_nonneg l)), ← abs_mul]
      congr 1
      ring
    _ ≤ (A * r ^ 2) * (2 * A * r + A * r) := by
      apply mul_le_mul ((abs_norm_sub_norm_le f l).trans hdiff) (add_le_add hf hl)
      · positivity
      · positivity
    _ = _ := by dsimp [r]; ring

/-- A common quadratic lower bound turns a cubic absolute error and a
quadratic coefficient error into a small logarithmic difference. -/
theorem freeSector_log_sub_log_le_of_nodal_error {u v a b c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hu : c * r ^ 2 ≤ u) (hv : c * r ^ 2 ≤ v)
    (herr : |u - v| ≤ (a * r + b) * r ^ 2) :
    |Real.log u - Real.log v| ≤ (a * r + b) / c := by
  have hbase : 0 < c * r ^ 2 := by positivity
  have hU : 0 < u := hbase.trans_le hu
  have hV : 0 < v := hbase.trans_le hv
  have hε : 0 ≤ (a * r + b) / c := by
    apply div_nonneg _ hc.le
    have h := (abs_nonneg _).trans herr
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hside (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hyb : c * r ^ 2 ≤ y)
      (he : x - y ≤ (a * r + b) * r ^ 2) : Real.log x - Real.log y ≤ (a * r + b) / c := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [show x / y - 1 = (x - y) / y by rw [sub_div, div_self hy.ne']]
    apply (div_le_iff₀ hy).mpr
    calc
      _ ≤ (a * r + b) * r ^ 2 := he
      _ = ((a * r + b) / c) * (c * r ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hyb hε
  apply abs_le.mpr
  constructor
  · have he : v - u ≤ (a * r + b) * r ^ 2 :=
      (le_abs_self (v - u)).trans (by rwa [abs_sub_comm])
    have h := hside v u hV hU hu he
    linarith
  · exact hside u v hU hV hv ((le_abs_self _).trans herr)

end

end TiltedIsing.Impl.RG

end
