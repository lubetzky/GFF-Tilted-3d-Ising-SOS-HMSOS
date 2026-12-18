-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureLogTruncation
public import TiltedIsing.Impl.Dimers.TorusPressureQuadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Quantitative regularity of the truncated pressure

§5.1 [`sec:fat-determinant`]. The truncated logarithm has Lipschitz constant O(N+1).
This allows the truncation level to grow slowly with the Fourier grid,
while the uniform-cell quadrature error still tends to zero.
-/

public section

namespace TiltedIsing.Impl.Dimers

open RG

private theorem log_sub_le_div {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hxy : x ≤ y) :
    Real.log y - Real.log x ≤ (y - x) / δ := by
  have hxpos := hδ.trans_le hx
  have hypos := hxpos.trans_le hxy
  rw [← Real.log_div (ne_of_gt hypos) (ne_of_gt hxpos)]
  calc
    Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
    _ = (y - x) / x := by field_simp
    _ ≤ (y - x) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hδ hx

/-- The truncated logarithm is globally Lipschitz even across its clipping
threshold. This bound applies to all real input values. -/
theorem abs_log_max_sub_log_max_le (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    |Real.log (max δ x) - Real.log (max δ y)| ≤ |x - y| / δ := by
  have hordered (a b : ℝ) (hab : a ≤ b) :
      |Real.log (max δ a) - Real.log (max δ b)| ≤ |a - b| / δ := by
    have hmax : max δ a ≤ max δ b := max_le_max_left δ hab
    have hlog : Real.log (max δ a) ≤ Real.log (max δ b) :=
      Real.log_le_log (hδ.trans_le (le_max_left _ _)) hmax
    rw [abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub]
    apply (log_sub_le_div hδ (le_max_left δ a) hmax).trans
    apply div_le_div_of_nonneg_right _ hδ.le
    have hm := abs_max_sub_max_le_abs a b δ
    simpa only [max_comm a δ, max_comm b δ, abs_sub_comm (max δ a),
      abs_of_nonneg (sub_nonneg.mpr hmax)] using hm
  rcases le_total x y with h | h
  · exact hordered x y h
  · simpa only [abs_sub_comm] using hordered y x h

private theorem exp_imaginary_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul]
  have hn : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I y
  rw [hn, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

/-- The physical symbol is globally Lipschitz, with its actual weights. -/
theorem kasteleynSymbol_norm_sub_le (w : LiquidHoneycombWeights) (p q : ℝ × ℝ) :
    ‖kasteleynSymbol w p - kasteleynSymbol w q‖ ≤ (w.b + w.c) * ‖p - q‖ := by
  have he : kasteleynSymbol w p - kasteleynSymbol w q =
      (w.b : ℂ) * (Complex.exp (Complex.I * (p.1 : ℂ)) - Complex.exp (Complex.I * (q.1 : ℂ))) +
      (w.c : ℂ) * (Complex.exp (Complex.I * (p.2 : ℂ)) - Complex.exp (Complex.I * (q.2 : ℂ))) := by
    unfold kasteleynSymbol
    ring
  rw [he]
  calc
    _ ≤ ‖(w.b : ℂ) * (Complex.exp (Complex.I * (p.1 : ℂ)) - Complex.exp (Complex.I * (q.1 : ℂ)))‖ +
        ‖(w.c : ℂ) * (Complex.exp (Complex.I * (p.2 : ℂ)) - Complex.exp (Complex.I * (q.2 : ℂ)))‖ := norm_add_le _ _
    _ ≤ w.b * |p.1 - q.1| + w.c * |p.2 - q.2| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos w.b_pos, abs_of_pos w.c_pos]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (exp_imaginary_sub_le _ _) w.b_pos.le)
        (mul_le_mul_of_nonneg_left (exp_imaginary_sub_le _ _) w.c_pos.le)
    _ ≤ (w.b + w.c) * ‖p - q‖ := by
      have hp : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
      have hq : |p.2 - q.2| ≤ ‖p - q‖ := norm_snd_le (p - q)
      nlinarith [w.b_pos, w.c_pos]

/-- Quantitative modulus used for the continuous grid quadrature. -/
theorem torusPressureTruncatedLog_sub_le (w : LiquidHoneycombWeights)
    (N : ℕ) (p q : ℝ × ℝ) :
    |torusPressureTruncatedLog w N p - torusPressureTruncatedLog w N q| ≤
      (((N : ℝ) + 1) * (w.b + w.c)) * ‖p - q‖ := by
  have h := abs_log_max_sub_log_max_le (1 / ((N : ℝ) + 1)) (by positivity)
    ‖kasteleynSymbol w p‖ ‖kasteleynSymbol w q‖
  apply h.trans
  have hnorm : |‖kasteleynSymbol w p‖ - ‖kasteleynSymbol w q‖| ≤
      (w.b + w.c) * ‖p - q‖ :=
    (abs_norm_sub_norm_le _ _).trans (kasteleynSymbol_norm_sub_le w p q)
  have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (N : ℝ) + 1)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul

end TiltedIsing.Impl.Dimers
