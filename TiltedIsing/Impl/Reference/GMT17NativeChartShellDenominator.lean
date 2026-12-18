-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Uniform derivatives of the normalized folded sine denominator -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG GMT17NativeShell
open scoped ContDiff

/-- Physical momentum in the coordinates of the positive-depth rescaled shell. -/
noncomputable def chartRescaledPhysicalMap (D : InfraredShellData) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-D.dStar.val / 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((-D.dStar.val / 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem chartRescaledPhysicalMap_apply (D : InfraredShellData) (q : ℝ × ℝ) :
    chartRescaledPhysicalMap D q = -D.dStar.val • chartCellMomentum q := by
  apply Prod.ext <;>
    simp [chartRescaledPhysicalMap, chartCellMomentum, Prod.smul_def, smul_eq_mul] <;> ring

theorem chartRescaledPhysicalMap_scale (D : InfraredShellData) (j : ℕ) (q : ℝ × ℝ) :
    -chartCellMomentum (infraredScale D j • q) = radius j • chartRescaledPhysicalMap D q := by
  rw [chartRescaledPhysicalMap_apply, smul_smul]
  apply Prod.ext <;>
    simp [chartCellMomentum, infraredScale, radius, Prod.smul_def, smul_eq_mul] <;> ring

/-- A sine divided by its dilation parameter has uniform derivatives on a
bounded interval in the undilated linear coordinate. -/
private theorem chartNormalizedSin_iteratedFDeriv_le (L : (ℝ × ℝ) →L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (R : ℝ) (hR : 1 ≤ R)
    (q : ℝ × ℝ) (hq : |L q| ≤ R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u => (t : ℂ)⁻¹ * (Real.sin (t * L u) : ℂ)) q‖ ≤
      R * (max ‖L‖ 1) ^ n := by
  let T := t • L
  let f : ℝ × ℝ → ℂ := fun u => Complex.ofRealCLM (Real.sin (T u))
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp T.contDiff)
  change ‖iteratedFDeriv ℝ n (fun u => (t : ℂ)⁻¹ • f u) q‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, f, T, ContinuousLinearMap.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have h : |Real.sin (t * L q)| ≤ |t * L q| := Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos ht] at h
    calc
      _ ≤ t⁻¹ * (t * |L q|) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = |L q| := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ ≤ R := hq
  | succ n =>
    have hU : ‖Complex.ofRealCLM‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hC := ContinuousLinearMap.iteratedFDeriv_comp_right (f := Real.sin) (i := n + 1)
      T (Real.contDiff_sin.of_le (show (↑(n + 1) : ℕ∞ω) ≤ ∞ by simp)) q le_rfl
    have hD : ‖iteratedFDeriv ℝ (n + 1) f q‖ ≤ (t * ‖L‖) ^ (n + 1) := by
      change ‖iteratedFDeriv ℝ (n + 1) (Complex.ofRealCLM ∘ (Real.sin ∘ T)) q‖ ≤ _
      rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
        (show ContDiffAt ℝ ∞ (Real.sin ∘ T) q from
          (Real.contDiff_sin.comp T.contDiff).contDiffAt) (by simp), hC]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      refine mul_le_of_le_one_left (norm_nonneg _) hU |>.trans ?_
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, T, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      apply mul_le_of_le_one_left (by positivity)
      simpa [T, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
        Real.abs_iteratedDeriv_sin_le_one (n + 1) (T q)
    calc
      _ ≤ t⁻¹ * (t * ‖L‖) ^ (n + 1) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = t ^ n * ‖L‖ ^ (n + 1) := by
        rw [mul_pow, pow_succ' t n]
        calc
          _ = (t⁻¹ * t) * (t ^ n * ‖L‖ ^ (n + 1)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ ht.ne', one_mul]
      _ ≤ R * (max ‖L‖ 1) ^ (n + 1) :=
        mul_le_mul ((pow_le_one₀ ht.le ht₁).trans hR)
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (by positivity) (by linarith)

/-- The two-coordinate sine denominator with the scale factored out. -/
noncomputable def chartNormalizedSineDenominator (D : InfraredShellData)
    (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (radius j : ℂ)⁻¹ *
    dirac (plusChirality (chartFirstMajorana w))
      (sineMomentum (radius j • chartRescaledPhysicalMap D q))

private theorem chartDirac_sine_eq (b : Bool) (p : ℝ × ℝ) :
    dirac b (sineMomentum p) =
      (-Complex.I) * (Real.sin p.1 : ℂ) + (if b then 1 else -1) * (Real.sin p.2 : ℂ) := by
  cases b <;> apply Complex.ext <;>
    simp only [dirac, sineMomentum, Bool.false_eq_true, ite_false, ite_true,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im] <;> ring

theorem chartNormalizedSineDenominator_contDiff (D : InfraredShellData)
    (j : ℕ) (w : Fin 2) : ContDiff ℝ ∞ (chartNormalizedSineDenominator D j w) := by
  have hp : ContDiff ℝ ∞ (fun q => radius j • chartRescaledPhysicalMap D q) := by fun_prop
  unfold chartNormalizedSineDenominator
  simp_rw [chartDirac_sine_eq]
  exact contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_fst.comp hp)))).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_snd.comp hp)))))

/-- On the active band the normalized sine denominator is separated from zero
by a constant independent of the depth. -/
theorem chartNormalizedSineDenominator_norm_lower (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (w : Fin 2) (q : ℝ × ℝ)
    (hq : shellLift j (radius j • chartRescaledPhysicalMap D q) ≠ 0) :
    1 / 3 ≤ ‖chartNormalizedSineDenominator D j w q‖ := by
  have hr : 0 < radius j := by unfold radius; positivity
  have h := chartInnerShell_sine_lower hj w hq
  rw [chartNormalizedSineDenominator, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, ← div_eq_inv_mul, le_div_iff₀ hr]
  simpa only [radius, inv_pow, div_eq_inv_mul, one_mul, mul_comm] using h

/-- Uniform factorial-square jets of the inverse normalized sine
denominator at all active momenta of the actual folded shell. -/
theorem chartNormalizedSineDenominator_inverse_jets (D : InfraredShellData) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (j : ℕ) (w : Fin 2) (q : ℝ × ℝ),
      ‖q‖ ≤ chartInnerLineRadius D →
      1 / 3 ≤ ‖chartNormalizedSineDenominator D j w q‖ →
      ∀ a b : ℕ, ‖shellMultiPartial (fun y => (chartNormalizedSineDenominator D j w y)⁻¹)
        (a, b) q‖ ≤ A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let L₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D)
  let L₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (chartRescaledPhysicalMap D)
  let L := max 1 (max ‖L₁‖ ‖L₂‖)
  let R := L * chartInnerLineRadius D
  have hL₁ : ‖L₁‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL₂ : ‖L₂‖ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL : 1 ≤ L := le_max_left _ _
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hL (le_max_left _ _)
  refine ⟨3, 4 * L * (1 + 3 * (2 * R)), by norm_num,
    by positivity, ?_⟩
  intro j w q hq hlower a b
  let f := chartNormalizedSineDenominator D j w
  let U := {x | f x ≠ 0}
  let t := radius j
  have ht : 0 < t := by dsimp [t, radius]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t, radius]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hf := chartNormalizedSineDenominator_contDiff D j w
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hqU : q ∈ U := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlower)
  have hnorm (T : (ℝ × ℝ) →L[ℝ] ℝ) (hT : ‖T‖ ≤ L) :
      |T q| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (T.le_opNorm q).trans (mul_le_mul hT hq (norm_nonneg _) (by positivity))
  let g (T : (ℝ × ℝ) →L[ℝ] ℝ) (u : ℝ × ℝ) :=
    (t : ℂ)⁻¹ * (Real.sin (t * T u) : ℂ)
  have hg (T : (ℝ × ℝ) →L[ℝ] ℝ) : ContDiff ℝ ∞ (g T) := by
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul T.contDiff)))
  have hgj (T : (ℝ × ℝ) →L[ℝ] ℝ) (hT : ‖T‖ ≤ L) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (g T) q‖ ≤ R * L ^ n :=
    (chartNormalizedSin_iteratedFDeriv_le T ht ht₁ R hR q (hnorm T hT) n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hT hL) _) (by positivity))
  let c : ℂ := if plusChirality (chartFirstMajorana w) then 1 else -1
  have hc : ‖c‖ = 1 := by unfold c; split_ifs <;> simp
  have he : f = fun u => (-Complex.I) • g L₁ u + c • g L₂ u := by
    funext u
    dsimp only [f, chartNormalizedSineDenominator]
    rw [chartDirac_sine_eq]
    change (t : ℂ)⁻¹ *
      ((-Complex.I) * (Real.sin (t * L₁ u) : ℂ) + c * (Real.sin (t * L₂ u) : ℂ)) = _
    simp only [g, smul_eq_mul]
    ring
  have hF (n : ℕ) : ‖iteratedFDeriv ℝ n f q‖ ≤ (2 * R) * L ^ n := by
    rw [he]
    change ‖iteratedFDeriv ℝ n
      ((fun u => (-Complex.I) • g L₁ u) + (fun u => c • g L₂ u)) q‖ ≤ _
    have H₁ : ContDiff ℝ ∞ (fun u => (-Complex.I) • g L₁ u) :=
      (hg L₁).const_smul (-Complex.I)
    have H₂ : ContDiff ℝ ∞ (fun u => c • g L₂ u) :=
      (hg L₂).const_smul c
    have h₁ := H₁.contDiffAt (x := q) |>.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
    have h₂ := H₂.contDiffAt (x := q) |>.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
    rw [iteratedFDeriv_add_apply h₁ h₂]
    have hg₁ : ContDiffAt ℝ (n : ℕ∞ω) (g L₁) q := (hg L₁).contDiffAt.of_le (by simp)
    have hg₂ : ContDiffAt ℝ (n : ℕ∞ω) (g L₂) q := (hg L₂).contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' hg₁, iteratedFDeriv_const_smul_apply' hg₂]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hc, norm_neg, Complex.norm_I, one_mul, one_mul]
    linarith only [hgj L₁ hL₁ n, hgj L₂ hL₂ n]
  refine (shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx) q hqU
    (1 / 3) (2 * R) L (by norm_num) (by linarith) (by linarith) hlower ?_ a b).trans_eq ?_
  · intro x y
    calc
      _ ≤ ‖iteratedFDeriv ℝ (x + y) f q‖ :=
        shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hqU x y
      _ ≤ (2 * R) * L ^ (x + y) := hF (x + y)
      _ ≤ _ := by
        have hfac : (1 : ℝ) ≤ ((x + y).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (x + y)
        exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  · norm_num

end TiltedIsing.Impl.Reference.GMT17Native
