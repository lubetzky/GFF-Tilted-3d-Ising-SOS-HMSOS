-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import Mathlib.Tactic

/-! # Uniform Taylor remainder bounds as the outer cutoff shrinks -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The higher derivatives of the compensating cutoff can grow as the
outer scale shrinks. The dilation of the shell Taylor remainder pays
exactly this growth because the running scale is at most the outer
scale. Only the common second-derivative constant enters the zeroth
and first order estimates (the proof of Lemma 5.18 [`lem:infrared-covariance`]; Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    {ι : Type*} (D : ι → InfraredShellData) {M R r : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hr : 0 ≤ r)
    (hjets : ∀ i n q, ‖iteratedFDeriv ℝ (n + 2) (D i).D q‖ ≤
      M * (R / (D i).dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i j w q, ‖q‖ ≤ r → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder (D i) j w) q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  let H := M * (Nat.factorial 2 : ℝ) ^ 2
  let A := M + H * (r ^ 2 + r)
  let B := max 1 R
  have hH : 0 < H := by dsimp [H]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨A, B, hA, zero_lt_one.trans_le hB, ?_⟩
  intro i j w q hq n
  let E := D i
  let s := infraredScale E j
  have hs : 0 < s := div_pos E.dStar.property (by positivity)
  have hsm := E.D_gevreyTwo.1
  have h2 (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 E.D x‖ ≤ H := by
    simpa [H, E] using hjets i 0 x
  cases n with
  | zero =>
    have ht := infrared_quadratic_taylor_bound hsm H hH.le h2 (E.p w) (s • q)
    rw [E.zero, sub_zero, (E.hasDifferential w).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at ht
    simp only [norm_iteratedFDeriv_zero, normalizedRescaledDispersionRemainder,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    change ‖E.D (E.p w + s • q) - E.differential w (s • q)‖ / |s| ^ 2 ≤ A
    rw [abs_of_pos hs, div_le_iff₀ (sq_pos_of_pos hs)]
    have hAr : H * r ^ 2 ≤ A := by
      dsimp [A]; nlinarith [mul_nonneg hH.le hr]
    calc
      _ ≤ H * (s * ‖q‖) ^ 2 := ht
      _ ≤ H * (s * r) ^ 2 := by gcongr
      _ = (H * r ^ 2) * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAr (sq_nonneg _)
  | succ n =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_one, normalizedRescaledDispersionRemainder_fderiv,
        norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have ht := infrared_fderiv_sub_le hsm H h2 (E.p w) (s • q)
      rw [(E.hasDifferential w).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at ht
      norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
      have hHr : H * r ≤ A := by
        dsimp [A]; nlinarith [mul_nonneg hH.le (sq_nonneg r)]
      exact ((inv_mul_le_iff₀ hs).mpr (calc
        _ ≤ H * (s * ‖q‖) := ht
        _ ≤ H * (s * r) := by gcongr
        _ = s * (H * r) := by ring)).trans
          (hHr.trans (le_mul_of_one_le_right hA.le hB))
    | succ n =>
      let f : (ℝ × ℝ) → ℂ := fun y => E.D (E.p w + y) - E.differential w y
      have hf : ContDiff ℝ ∞ f := (hsm.comp (contDiff_const.add contDiff_id)).sub (E.differential w).contDiff
      have he : normalizedRescaledDispersionRemainder E j w = fun y => ((s : ℂ) ^ 2)⁻¹ • f (s • y) := by
        funext y
        simp only [normalizedRescaledDispersionRemainder, f, localDispersion, linearDispersion, smul_eq_mul,
          div_eq_mul_inv, s]
        ring
      change ‖iteratedFDeriv ℝ (n + 2) (normalizedRescaledDispersionRemainder E j w) q‖ ≤ _
      have hfscaled : ContDiff ℝ ∞ (fun y => f (s • y)) := hf.comp (contDiff_id.const_smul s)
      rw [he, iteratedFDeriv_const_smul_apply' (hfscaled.contDiffAt.of_le (by simp)),
        norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have hdil := infrared_iteratedFDeriv_translate_scale_bound hf 0 s hs (n + 2) q
      simp only [zero_add] at hdil
      have hder : ‖iteratedFDeriv ℝ (n + 2) f (s • q)‖ ≤
          M * (R / E.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hshift : ContDiff ℝ ∞ (fun x => E.D (E.p w + x)) :=
          hsm.comp (contDiff_const.add contDiff_id)
        rw [show f = (fun x => E.D (E.p w + x) - E.differential w x) from rfl,
          infrared_iteratedFDeriv_sub_linear_high hshift,
          iteratedFDeriv_comp_add_left]
        exact hjets i n _
      have hr' : R / E.dStar.val * s ≤ B := by
        calc
          _ = R * (s / E.dStar.val) := by ring
          _ ≤ R := mul_le_of_le_one_right hR.le
            ((div_le_one E.dStar.property).mpr (infraredScale_le_dStar E j))
          _ ≤ B := le_max_right _ _
      have hMA : M ≤ A := le_add_of_nonneg_right (by positivity)
      calc
        _ ≤ (s ^ 2)⁻¹ *
            ((M * (R / E.dStar.val) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2) * s ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hdil.trans (mul_le_mul_of_nonneg_right hder (by positivity))) (by positivity)
        _ = M * (R / E.dStar.val * s) ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
          rw [pow_add s n 2, mul_pow]
          field_simp
        _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
          have hpow := pow_le_pow_left₀ (mul_nonneg (div_nonneg hR.le E.dStar.property.le) hs.le) hr' n
          have hpow' := pow_le_pow_right₀ hB (show n ≤ n + 2 by omega)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hMA (hpow.trans hpow')
            (pow_nonneg (mul_nonneg (div_nonneg hR.le E.dStar.property.le) hs.le) _) hA.le) (sq_nonneg _)

end TiltedIsing.Impl.RG
