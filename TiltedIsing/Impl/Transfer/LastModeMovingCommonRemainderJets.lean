-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGlobalGevrey
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import Mathlib.Tactic

/-! # Common jets of the actual matched Taylor remainder -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ContDiff Topology

theorem lastMode_remainderJets_of_commonSymbol
    (radius S A₀ R₀ : ℝ) (hradius : 0 ≤ radius) (hA₀ : 0 < A₀) (hR₀ : 0 < R₀) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (D : InfraredShellData), D.dStar.1 ≤ S →
      ContDiff ℝ ∞ D.D →
      (∀ n q, ‖iteratedFDeriv ℝ n D.D q‖ ≤ A₀ * R₀ ^ n * (Nat.factorial n : ℝ) ^ 2) →
      ∀ j flavor q, ‖q‖ ≤ radius → ∀ n : ℕ,
        ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder D j flavor) q‖ ≤
          A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  let M := A₀ * R₀ ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  let Smax := max S 1
  let B := max (R₀ * Smax) 1
  let A := A₀ + M * (radius + 1) ^ 2 + M * (radius + 1) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hS : 1 ≤ Smax := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, B, hA, lt_of_lt_of_le zero_lt_one hB, ?_⟩
  intro D hDS hf hb j flavor q hq n
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hsS : s ≤ Smax := (infraredScale_le_dStar D j).trans (hDS.trans (le_max_left _ _))
  have hq' : ‖q‖ ≤ radius + 1 := hq.trans (le_add_of_nonneg_right (by norm_num))
  have hderiv := (D.hasDifferential flavor).fderiv
  have htaylor := infrared_quadratic_taylor_bound hf M hM.le (hb 2)
    (D.p flavor) (s • q)
  rw [D.zero, sub_zero, hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at htaylor
  have hs' : 0 < infraredScale D j := by simpa [s] using hs
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, normalizedRescaledDispersionRemainder,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    change ‖D.D (D.p flavor + infraredScale D j • q) -
      D.differential flavor (infraredScale D j • q)‖ /
        |infraredScale D j| ^ 2 ≤ A
    rw [abs_of_pos hs']
    apply (div_le_iff₀ (sq_pos_of_pos hs')).mpr
    calc
      _ ≤ M * (s * ‖q‖) ^ 2 := htaylor
      _ ≤ M * (s * (radius + 1)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq' hs.le) 2
        · exact hM.le
      _ = M * s ^ 2 * (radius + 1) ^ 2 := by ring
      _ ≤ A * s ^ 2 := by
        have hfac : M * (radius + 1) ^ 2 ≤ A := by dsimp [A]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hfac (sq_nonneg s)]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, normalizedRescaledDispersionRemainder_fderiv,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hvar := infrared_fderiv_sub_le hf M (hb 2) (D.p flavor) (s • q)
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hvar
    have hlow : s⁻¹ * ‖fderiv ℝ D.D (D.p flavor + s • q) - D.differential flavor‖ ≤
        M * (radius + 1) := by
      apply (inv_mul_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ M * s by positivity)]
    norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
    have hcoef : M * (radius + 1) ≤ A := by dsimp [A]; nlinarith
    have hbound : M * (radius + 1) ≤ A * B := by
      calc
        _ ≤ A := hcoef
        _ ≤ A * B := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hB)]
    exact hlow.trans hbound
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
        A₀ * R₀ ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
      change ‖iteratedFDeriv ℝ (n + 2)
        (fun y => D.D (D.p flavor + y) - D.differential flavor y) (s • q)‖ ≤ _
      have hshift : ContDiff ℝ ∞ (fun y => D.D (D.p flavor + y)) :=
        hf.comp (contDiff_const.add contDiff_id)
      rw [infrared_iteratedFDeriv_sub_linear_high hshift]
      rw [iteratedFDeriv_comp_add_left]
      exact hb _ _
    have hpow : s ^ n ≤ Smax ^ n := pow_le_pow_left₀ hs.le hsS n
    calc
      _ ≤ (s ^ 2)⁻¹ *
          ((A₀ * R₀ ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2) * s ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left
          (hdil.trans (mul_le_mul_of_nonneg_right hhigh (by positivity))) (by positivity)
      _ = A₀ * R₀ ^ 2 * (R₀ ^ n * s ^ n) *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        rw [pow_add]
        field_simp
        ring
      _ ≤ A₀ * R₀ ^ 2 * (R₀ ^ n * Smax ^ n) *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hcoeff : 0 ≤ A₀ * R₀ ^ 2 * R₀ ^ n := by positivity
        have h := mul_le_mul_of_nonneg_left hpow hcoeff
        nlinarith [mul_nonneg hcoeff (sq_nonneg (Nat.factorial (n + 2) : ℝ))]
      _ = A₀ * R₀ ^ 2 * (R₀ * Smax) ^ n *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by rw [mul_pow]
      _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hpowB : (R₀ * Smax) ^ n ≤ B ^ n :=
          pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
        have hBpow : B ^ n ≤ B ^ (n + 2) := by gcongr; omega
        have hcoef : A₀ * R₀ ^ 2 ≤ A := by
          dsimp [A, M]
          nlinarith [sq_nonneg (Nat.factorial 2 : ℝ)]
        have hfirst : A₀ * R₀ ^ 2 * (R₀ * Smax) ^ n ≤ A * B ^ n := by
          exact mul_le_mul hcoef hpowB (by positivity) (by positivity)
        have hsecond : A * B ^ n ≤ A * B ^ (n + 2) :=
          mul_le_mul_of_nonneg_left hBpow hA.le
        calc
          _ ≤ A * B ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hfirst (by positivity)
          _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsecond (by positivity)

/-- On any fixed ball, the normalized rescaled dispersion remainder of every matched dispersion
`M` whose physical setup is `F.physicalSetup a` has Gevrey jets `A * B ^ n * (n!) ^ 2`, for every
shell and flavor, with `A` and `B` uniform in the parameter `a` of the moving family. The scale is
the outer scale `F.s₀`. This is the uniform rescaled Gevrey bound on the remainder
`D_y - L_{y,±}` in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]
(§5.4.3 [`sec:physical-matching`]), which gives the moving family the shell estimates of
§5.4.2 [`sec:critical-flow`] uniformly. -/
theorem lastMode_uniformMatchedRemainderJets
    (F : DressedDispersionSourceExactZeroFamily) (radius : ℝ) (hradius : 0 ≤ radius) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ j flavor q, ‖q‖ ≤ radius → ∀ n : ℕ,
        ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder M.infrared.shell j flavor) q‖ ≤
          A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A₀, R₀, hA₀, hR₀, hsm, hbound⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  obtain ⟨A, B, hA, hB, hrem⟩ :=
    lastMode_remainderJets_of_commonSymbol radius F.s₀.1 A₀ R₀ hradius hA₀ hR₀
  refine ⟨A, B, hA, hB, ?_⟩
  intro a β δ w Dk M hP
  have hscale : M.infrared.shell.dStar.1 = F.s₀.1 := by
    have h := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
    change infraredScale M.infrared.shell 0 = F.s₀.1 at h
    simpa only [infraredScale, pow_zero, div_one] using h
  apply hrem M.infrared.shell hscale.le
  · rw [M.infrared_symbol_eq, hP]
    exact hsm a
  · rw [M.infrared_symbol_eq, hP]
    exact hbound a

end TiltedIsing.Impl.Transfer
