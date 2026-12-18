-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationSymbolGevrey
import Mathlib.Tactic

/-! # The simple-zero gain for the actual external multiplier

The normalized dispersion `μ(p+dq)/d` in Step 1 of the proof of Proposition 5.12 [`st:first-external`] has uniform
Gevrey bounds on the rescaled support, including the zeroth derivative.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Normalization of a smooth symbol at one of its zeros (Step 1 of the proof of Proposition 5.12 [`st:first-external`]).
This is a definition on all of the momentum plane. -/
@[expose] noncomputable def firstIntegrationNormalizedSymbol
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (d : ℝ) (q : ℝ × ℝ) : ℂ :=
  (d : ℂ)⁻¹ • f (p+d • q)

/-- The normalized symbol remains smooth on its entire carrier. -/
theorem firstIntegrationNormalizedSymbol_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) (d : ℝ) :
    ContDiff ℝ ∞ (firstIntegrationNormalizedSymbol f p d) :=
  (hf.comp (contDiff_const.add (contDiff_id.const_smul d))).const_smul _

/-- Uniform rescaled derivative bounds near every zero of a fixed Gevrey
symbol. The constants precede the center and the scale. The mean-value
estimate at order zero is what supplies the factor `d` in `μζ_d`. -/
theorem firstIntegrationNormalizedSymbol_uniform_derivatives
    {f : ℝ × ℝ → ℂ} (hf : IsGevreyTwo f) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ p, f p = 0 → ∀ d : ℝ,
      0 < d → d ≤ 1 → ∀ q : ℝ × ℝ, ‖q‖ ≤ 2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (firstIntegrationNormalizedSymbol f p d) q‖ ≤
        A*B^n*(Nat.factorial n : ℝ)^2 := by
  obtain ⟨hsm,A,R,hA,hR,hbound⟩ := hf
  refine ⟨A+2*A*R,R,by positivity,hR,?_⟩
  intro p hp d hd hd₁ q hq n
  let H : ℝ × ℝ → ℂ := fun y => f (p+d • y)
  have hH : ContDiff ℝ ∞ H := hsm.comp (contDiff_const.add (contDiff_id.const_smul d))
  change ‖iteratedFDeriv ℝ n (fun y => (d : ℂ)⁻¹ • H y) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le (by simp)),norm_smul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,
      one_pow,mul_one]
    have hder : ∀ y : ℝ × ℝ, ‖fderiv ℝ f y‖ ≤ A*R := by
      intro y
      simpa [norm_iteratedFDeriv_one] using hbound 1 y
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun y _ => hsm.differentiable (by simp) y)
      (fun y _ => hder y) convex_univ (Set.mem_univ p) (Set.mem_univ (p+d • q))
    rw [hp,sub_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hlip
    have hHb : ‖H q‖ ≤ A*R*d*2 := by
      dsimp [H]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ A*R*d by positivity)]
    have hh := mul_le_mul_of_nonneg_left hHb (inv_nonneg.mpr hd.le)
    have he : d⁻¹*(A*R*d*2) = 2*A*R := by field_simp
    rw [he] at hh
    linarith
  | succ n =>
    have hraw := (infrared_iteratedFDeriv_translate_scale_bound hsm p d hd (n+1) q).trans
      (mul_le_mul_of_nonneg_right (hbound (n+1) (p+d • q)) (by positivity))
    have hdn : d^n ≤ 1 := pow_le_one₀ hd.le hd₁
    calc
      _ ≤ d⁻¹*((A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2)*d^(n+1)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hd.le)
      _ = A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2*d^n := by
        rw [pow_succ]; field_simp; ring
      _ ≤ A*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2 :=
        mul_le_of_le_one_right (by positivity) hdn
      _ ≤ (A+2*A*R)*R^(n+1)*(Nat.factorial (n+1) : ℝ)^2 := by
        gcongr
        nlinarith [mul_pos hA hR]

end TiltedIsing.Impl.RG
