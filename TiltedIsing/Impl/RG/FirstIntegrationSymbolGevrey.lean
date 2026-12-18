-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalProfiles
import Mathlib.Tactic

/-! # Gevrey bounds for the actual honeycomb symbol

The dispersion in Step 1 of the proof of Proposition 5.12 [`st:first-external`] is the finite trigonometric polynomial
`kasteleynSymbol`, rather than an unspecified smooth symbol.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- A purely imaginary linear phase has globally bounded derivatives of
all orders, with exponential growth controlled by its linear norm. -/
theorem firstIntegration_phase_iteratedFDeriv_bound
    (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : ∀ q, (L q).re = 0) (n : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) q‖ ≤ ‖L‖^n := by
  let f : ℝ × ℝ → ℂ := fun y => Complex.exp (L y)
  have hf : ContDiff ℝ ∞ f :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp L.contDiff
  let S : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight L).restrictScalars ℝ
  have hS : ‖S‖ ≤ ‖L‖ := by
    apply S.opNorm_le_bound (norm_nonneg L)
    intro z
    change ‖z • L‖ ≤ ‖L‖*‖z‖
    rw [norm_smul,mul_comm]
  have hd : fderiv ℝ f = S ∘ f := by
    funext y
    exact (L.hasFDerivAt.cexp).fderiv
  induction n with
  | zero => simp [f, norm_iteratedFDeriv_zero, Complex.norm_exp, hL]
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,hd,
      S.iteratedFDeriv_comp_left (hf.contDiffAt.of_le (by simp)) le_rfl]
    apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    calc
      ‖S‖ * ‖iteratedFDeriv ℝ n f q‖ ≤ ‖L‖ * ‖L‖^n :=
        mul_le_mul hS ih (norm_nonneg _) (norm_nonneg _)
      _ = ‖L‖^(n+1) := by ring

/-- A purely imaginary linear phase is Gevrey of order two. -/
theorem firstIntegration_phase_isGevreyTwo
    (L : (ℝ × ℝ) →L[ℝ] ℂ) (hL : ∀ q, (L q).re = 0) :
    IsGevreyTwo (fun q => Complex.exp (L q)) := by
  refine ⟨((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
    L.contDiff,1,max ‖L‖ 1,by norm_num,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro n q
  calc
    _ ≤ ‖L‖^n := firstIntegration_phase_iteratedFDeriv_bound L hL n q
    _ ≤ (max ‖L‖ 1)^n := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
    _ ≤ 1 * (max ‖L‖ 1)^n * (Nat.factorial n : ℝ)^2 := by
      have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ)^2 := by
        have : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hfac (show 0 ≤ (max ‖L‖ 1)^n by positivity)]

/-- Constant multiplication preserves global factorial-square bounds. -/
theorem firstIntegration_isGevreyTwo_const_mul {f : ℝ × ℝ → ℂ}
    (hf : IsGevreyTwo f) (c : ℂ) : IsGevreyTwo (fun q => c*f q) := by
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ := hf
  refine ⟨contDiff_const.mul hsm,(‖c‖+1)*A,B,by positivity,hB,?_⟩
  intro n q
  have he : (fun q => c*f q) = fun q => c • f q := rfl
  rw [he,iteratedFDeriv_const_smul_apply' (hsm.contDiffAt.of_le (by simp)),norm_smul]
  calc
    _ ≤ ‖c‖*(A*B^n*(Nat.factorial n : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hjet n q) (norm_nonneg _)
    _ ≤ ((‖c‖+1)*A)*B^n*(Nat.factorial n : ℝ)^2 := by
      nlinarith [show 0 ≤ A*B^n*(Nat.factorial n : ℝ)^2 by positivity]

/-- The actual honeycomb dispersion has global Gevrey-2 bounds. This
discharges the smooth-symbol ingredient of Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
theorem kasteleynSymbol_isGevreyTwo (w : LiquidHoneycombWeights) :
    IsGevreyTwo (kasteleynSymbol w) := by
  let L₁ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let L₂ : (ℝ × ℝ) →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h₁ := firstIntegration_phase_isGevreyTwo L₁ (by intro q; simp [L₁])
  have h₂ := firstIntegration_phase_isGevreyTwo L₂ (by intro q; simp [L₂])
  have hc : IsGevreyTwo (fun _ : ℝ × ℝ => (w.a : ℂ)) := by
    refine ⟨contDiff_const,w.a+1,1,by linarith [w.a_pos],by norm_num,?_⟩
    intro n q
    cases n with
    | zero => simp [norm_iteratedFDeriv_zero,abs_of_pos w.a_pos]
    | succ n =>
      simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith [w.a_pos]) (by positivity)) (sq_nonneg _)
  convert isGevreyTwo_add (isGevreyTwo_add hc
    (firstIntegration_isGevreyTwo_const_mul h₁ (w.b : ℂ)))
    (firstIntegration_isGevreyTwo_const_mul h₂ (w.c : ℂ)) using 1
  funext q
  rfl

end TiltedIsing.Impl.RG
