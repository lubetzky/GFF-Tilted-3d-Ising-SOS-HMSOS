-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetNorm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Uniform derivatives of the normalized rescaled dispersion

The division by the shell scale is compensated by the simple zero for the
zeroth derivative and by the dilation for every positive derivative
(the proof of Lemma 5.18 [`lem:infrared-covariance`]). Constants are uniform in the shell index and flavor.
-/

public section
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- Quantitative derivative bound under affine scalar dilation. -/
theorem infrared_iteratedFDeriv_translate_scale_bound
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p + s • y)) q‖ ≤
      ‖iteratedFDeriv ℝ n f (p + s • q)‖ * s ^ n := by
  let H : ℝ × ℝ → ℂ := fun y => f (p + y)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add contDiff_id)
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (f := H) (i := n) L hH q (by simp)
  have hnorm : ‖L‖ = s := by simp [L, norm_smul, abs_of_pos hs]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n H (L q)) (fun _ => L)
  rw [← hcomp] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hnorm] at h
  have hshift : iteratedFDeriv ℝ n H (L q) = iteratedFDeriv ℝ n f (p + L q) :=
    iteratedFDeriv_comp_add_left n p (L q)
  rw [hshift] at h
  simpa only [H, L, Function.comp_def, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] using h

/-- The actual normalized dispersion is globally smooth. Its global
zeroth-order bound need not be uniform in the scale. -/
theorem normalizedRescaledLocalDispersion_contDiff (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) : ContDiff ℝ ∞ (normalizedRescaledLocalDispersion D j flavor) := by
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      D.p flavor + infraredScale D j • q) :=
    contDiff_const.add (contDiff_id.const_smul _)
  have h := D.D_gevreyTwo.1.comp hmap
  have hsmul (y : ℝ × ℝ) : infraredScale D j • y =
      (infraredScale D j * y.1, infraredScale D j * y.2) := rfl
  convert h.div_const (infraredScale D j : ℂ) using 1
  funext y
  simp [normalizedRescaledLocalDispersion, localDispersion, Function.comp_apply, hsmul]

/-- Uniform all-order Fréchet bounds on the radius-two common rescaled ball. -/
theorem normalizedRescaledLocalDispersion_uniform_derivatives (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j flavor q, momentumNorm q ≤ 2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (normalizedRescaledLocalDispersion D j flavor) q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hf, A, R, hA, hR, hbound⟩ := D.D_gevreyTwo
  let S : ℝ := max D.dStar.1 1
  have hS : 1 ≤ S := le_max_right _ _
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  refine ⟨A + 2 * A * R, R * S, by positivity, mul_pos hR hSpos, ?_⟩
  intro j flavor q hq n
  let s := infraredScale D j
  have hs : 0 < s := by dsimp [s, infraredScale]; exact div_pos D.dStar.property (by positivity)
  have hsS : s ≤ S := (infraredScale_le_dStar D j).trans (le_max_left _ _)
  let H : ℝ × ℝ → ℂ := fun y => D.D (D.p flavor + s • y)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add (contDiff_id.const_smul s))
  have heq : normalizedRescaledLocalDispersion D j flavor = fun y =>
      (s : ℂ)⁻¹ • H y := by
    funext y
    have hsmul : s • y = (s * y.1, s * y.2) := rfl
    simp only [normalizedRescaledLocalDispersion, localDispersion, H, hsmul,
      smul_eq_mul, div_eq_mul_inv]
    change _ = (s : ℂ)⁻¹ * _
    rw [mul_comm]
  rw [heq, iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp)), norm_smul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_pow, mul_one]
    have hder : ∀ y : ℝ × ℝ, ‖fderiv ℝ D.D y‖ ≤ A * R := by
      intro y
      simpa [norm_iteratedFDeriv_one] using hbound 1 y
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun y _ => hf.differentiable (by simp) y)
      (fun y _ => hder y) convex_univ (Set.mem_univ (D.p flavor))
      (Set.mem_univ (D.p flavor + s • q))
    rw [D.zero, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs] at hlip
    have hq' : ‖q‖ ≤ 2 := (momentumProductNorm_le q).trans hq
    have hHbound : ‖H q‖ ≤ (A * R) * s * 2 := by
      dsimp [H]
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ A * R * s by positivity)]
    have h := mul_le_mul_of_nonneg_left hHbound (inv_nonneg.mpr hs.le)
    have hcancel : s⁻¹ * (A * R * s * 2) = 2 * A * R := by field_simp
    rw [hcancel] at h
    linarith
  | succ n =>
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hf (D.p flavor) s hs (n + 1) q
    have hraw : ‖iteratedFDeriv ℝ (n + 1) H q‖ ≤
        (A * R ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1) :=
      hdil.trans (mul_le_mul_of_nonneg_right (hbound _ _) (by positivity))
    have hpow : s ^ n ≤ S ^ (n + 1) :=
      (pow_le_pow_left₀ hs.le hsS n).trans (pow_le_pow_right₀ hS (by omega))
    calc
      _ ≤ s⁻¹ * ((A * R ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hs.le)
      _ = A * R ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * s ^ n := by
        rw [pow_succ]; field_simp; ring
      _ ≤ A * R ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * S ^ (n + 1) := by gcongr
      _ ≤ (A + 2 * A * R) * (R * S) ^ (n + 1) *
          (Nat.factorial (n + 1) : ℝ) ^ 2 := by
        rw [mul_pow]
        have : A ≤ A + 2 * A * R := le_add_of_nonneg_right (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right this
          (show 0 ≤ R ^ (n + 1) * S ^ (n + 1) *
            (Nat.factorial (n + 1) : ℝ) ^ 2 by positivity)]

/-- A single denominator lower bound works for every rescaled shell and flavor. -/
theorem normalizedRescaledLocalDispersion_uniform_lower (D : InfraredShellData) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j flavor q,
      1 / 2 ≤ momentumNorm q → momentumNorm q ≤ 2 →
        δ ≤ ‖normalizedRescaledLocalDispersion D j flavor q‖ := by
  obtain ⟨c, hc⟩ := local_and_linear_dispersion_lower_bound D
  refine ⟨c.1 / 2, div_pos c.property (by norm_num), ?_⟩
  intro j flavor q hlow hupp
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hnorm := momentumNorm_scale q (infraredScale D j) hs
  have hchart : momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
      4 * D.dStar.1 := by
    rw [hnorm]
    have := infraredScale_le_dStar D j
    nlinarith [mul_le_mul_of_nonneg_left hupp hs.le, D.dStar.property]
  have h := (hc flavor _ hchart).1
  change c.1 / 2 ≤ ‖localDispersion D flavor _ / (infraredScale D j : ℂ)‖
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, le_div_iff₀ hs]
  rw [hnorm] at h
  nlinarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ c.1 * infraredScale D j from mul_nonneg c.property.le hs.le)]

/-- Uniform Gevrey-2 coordinate bounds for the actual reciprocal denominator
on the common annulus. Every analytic and Leibniz premise is discharged. -/
theorem normalizedRescaledLocalDispersion_inverse_uniform_jets (D : InfraredShellData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q,
      1 / 2 ≤ momentumNorm q → momentumNorm q ≤ 2 → ∀ a b : ℕ,
      ‖shellMultiPartial (fun y => (normalizedRescaledLocalDispersion D j flavor y)⁻¹)
          (a, b) q‖ ≤ C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hderiv⟩ := normalizedRescaledLocalDispersion_uniform_derivatives D
  obtain ⟨δ, hδ, hlower⟩ := normalizedRescaledLocalDispersion_uniform_lower D
  refine ⟨δ⁻¹, 4 * B * (1 + δ⁻¹ * A), by positivity, by positivity, ?_⟩
  intro j flavor q hlow hupp
  let f := normalizedRescaledLocalDispersion D j flavor
  let U := {x | f x ≠ 0}
  have hf : ContDiff ℝ ∞ f := normalizedRescaledLocalDispersion_contDiff D j flavor
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hq : q ∈ U := by
    change f q ≠ 0
    exact norm_pos_iff.mp (hδ.trans_le (hlower j flavor q hlow hupp))
  apply shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx)
    q hq δ A B hδ hA hB (hlower j flavor q hlow hupp)
  intro a b
  exact (shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hq a b).trans
    (hderiv j flavor q hupp (a + b))

end TiltedIsing.Impl.RG
