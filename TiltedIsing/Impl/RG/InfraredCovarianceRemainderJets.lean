-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # Normalized quadratic dispersion remainder

This is the Taylor numerator in the source's rescaled comparison symbol
`b_j` in the proof of Lemma 5.18 [`lem:infrared-covariance`]. It is defined on the whole momentum carrier.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The actual quadratic Taylor numerator divided by the square of the
shell scale (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
@[expose] noncomputable def normalizedRescaledDispersionRemainder
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (localDispersion D flavor (infraredScale D j • q) -
    linearDispersion D flavor (infraredScale D j • q)) /
      (infraredScale D j : ℂ) ^ 2

/-- Subtracting the actual tangent map removes no derivative of order
at least two. -/
theorem infrared_iteratedFDeriv_sub_linear_high
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ × ℝ →L[ℝ] ℂ)
    (n : ℕ) (q : ℝ × ℝ) :
    iteratedFDeriv ℝ (n + 2) (fun y => f y - L y) q =
      iteratedFDeriv ℝ (n + 2) f q := by
  rw [show (fun y => f y - L y) = f - ⇑L by ext y; rfl]
  rw [iteratedFDeriv_sub_apply
    (hf.contDiffAt.of_le (by simp)) ((L.contDiff : ContDiff ℝ ∞ L).contDiffAt.of_le (by simp))]
  have hz : iteratedFDeriv ℝ (n + 2) L q = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
    rw [show fderiv ℝ (⇑L) = (fun _ => L) by funext y; exact L.fderiv]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  rw [hz, sub_zero]

/-- The normalized quadratic remainder is smooth at every momentum,
including outside the annulus. -/
theorem normalizedRescaledDispersionRemainder_contDiff (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (normalizedRescaledDispersionRemainder D j flavor) := by
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D j • q) :=
    contDiff_id.const_smul _
  exact (((D.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)).comp hmap).sub
    ((D.differential flavor).contDiff.comp hmap)).div_const _

/-- Its first derivative is the actual variation of the differential,
with exactly one inverse power of the shell scale. -/
theorem normalizedRescaledDispersionRemainder_fderiv (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) :
    fderiv ℝ (normalizedRescaledDispersionRemainder D j flavor) q =
      (infraredScale D j : ℂ)⁻¹ •
        (fderiv ℝ D.D (D.p flavor + infraredScale D j • q) - D.differential flavor) := by
  let s := infraredScale D j
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    exact ne_of_gt (show 0 < s by simp [s, infraredScale, D.dStar.property]))
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have h1 := ((D.D_gevreyTwo.1.differentiable (by simp) (D.p flavor + s • q)).hasFDerivAt.comp q
    (L.hasFDerivAt.const_add (D.p flavor)))
  have h2 := (D.differential flavor).hasFDerivAt.comp q L.hasFDerivAt
  have h := ((h1.sub h2).const_smul (((s : ℂ) ^ 2)⁻¹)).fderiv
  convert h using 1
  · congr 1
    funext y
    simp only [normalizedRescaledDispersionRemainder, localDispersion, linearDispersion,
      L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Function.comp_def,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    change (s : ℂ)⁻¹ * (_ - _) = ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ) * _ - (s : ℂ) * _)
    field_simp
    ring

/-- Uniform all-order bounds for the actual normalized Taylor numerator
on the fixed radius-two ball. The low orders use Taylor cancellation;
the higher orders use the original dispersion's Gevrey estimate. -/
theorem normalizedRescaledDispersionRemainder_uniform_derivatives (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j flavor q, momentumNorm q ≤ 2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder D j flavor) q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hf, A, R, hA, hR, hb⟩ := D.D_gevreyTwo
  let M := A * R ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  let S := max D.dStar.1 1
  have hS : 1 ≤ S := le_max_right _ _
  let B := max (R * S) 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨A + 6 * M, B, by positivity, zero_lt_one.trans_le hB, ?_⟩
  intro j flavor q hq n
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hsS : s ≤ S := (infraredScale_le_dStar D j).trans (le_max_left _ _)
  have hq' : ‖q‖ ≤ 2 := (momentumProductNorm_le q).trans hq
  have hder := (D.hasDifferential flavor).fderiv
  have htaylor := infrared_quadratic_taylor_bound hf M hM.le (hb 2) (D.p flavor) (s • q)
  rw [D.zero, sub_zero, hder, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at htaylor
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, normalizedRescaledDispersionRemainder,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < infraredScale D j from hs),
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    change ‖D.D (D.p flavor + s • q) - D.differential flavor (s • q)‖ / s ^ 2 ≤ _
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    calc
      _ ≤ M * (s * ‖q‖) ^ 2 := htaylor
      _ = M * s ^ 2 * ‖q‖ ^ 2 := by ring
      _ ≤ M * s ^ 2 * 4 := by gcongr; nlinarith [norm_nonneg q]
      _ ≤ (A + 6 * M) * s ^ 2 := by nlinarith [sq_nonneg s]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, normalizedRescaledDispersionRemainder_fderiv,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hvar := infrared_fderiv_sub_le hf M (hb 2) (D.p flavor) (s • q)
    rw [hder, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hvar
    have hlow : s⁻¹ * ‖fderiv ℝ D.D (D.p flavor + s • q) - D.differential flavor‖ ≤ 2 * M := by
      apply (inv_mul_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ M * s by positivity)]
    norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
    exact hlow.trans (by nlinarith)
  · let F := fun y : ℝ × ℝ => D.D (D.p flavor + y) - D.differential flavor y
    have hF : ContDiff ℝ ∞ F :=
      (hf.comp (contDiff_const.add contDiff_id)).sub (D.differential flavor).contDiff
    have he : normalizedRescaledDispersionRemainder D j flavor =
        fun y => ((s : ℂ) ^ 2)⁻¹ • F (s • y) := by
      funext y
      simp only [normalizedRescaledDispersionRemainder, F, localDispersion,
        linearDispersion, smul_eq_mul, div_eq_mul_inv, s]
      ring
    have hFs : ContDiff ℝ ∞ (fun y => F (s • y)) := hF.comp (contDiff_id.const_smul s)
    rw [he, iteratedFDeriv_const_smul_apply'
      (hFs.contDiffAt.of_le (by simp)), norm_smul,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hF 0 s hs (n + 2) q
    simp only [zero_add] at hdil
    have hhigh : ‖iteratedFDeriv ℝ (n + 2) F (s • q)‖ ≤
        A * R ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
      change ‖iteratedFDeriv ℝ (n + 2) (fun y => D.D (D.p flavor + y) - D.differential flavor y) (s • q)‖ ≤ _
      have hshift : ContDiff ℝ ∞ (fun y => D.D (D.p flavor + y)) :=
        hf.comp (contDiff_const.add contDiff_id)
      rw [infrared_iteratedFDeriv_sub_linear_high hshift]
      rw [iteratedFDeriv_comp_add_left]
      exact hb _ _
    have hpow : s ^ n ≤ S ^ (n + 2) :=
      (pow_le_pow_left₀ hs.le hsS n).trans (pow_le_pow_right₀ hS (by omega))
    calc
      _ ≤ (s ^ 2)⁻¹ * ((A * R ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2) * s ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left
          (hdil.trans (mul_le_mul_of_nonneg_right hhigh (by positivity))) (by positivity)
      _ = A * R ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 * s ^ n := by
        rw [pow_add]; field_simp; ring
      _ ≤ A * R ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 * S ^ (n + 2) := by gcongr
      _ = A * (R * S) ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by rw [mul_pow]; ring
      _ ≤ (A + 6 * M) * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        gcongr
        · linarith
        · exact le_max_left _ _

end TiltedIsing.Impl.RG
