-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedJets
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Family-uniform adapted Taylor remainder jets

The uniform dressed Gevrey bound, the common shell scale, and the simple-zero annulus give one
factorial-square bound for every rescaled Taylor remainder in the moving family. This is the
quadratic input for the covariance remainder and running-curvature estimates (Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- The normalized nonlinear Taylor remainder has common factorial-square jets on the Euclidean
ball containing every adapted annulus. -/
theorem DressedDispersionSourceFamilySmall.adaptedNormalizedRemainder_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ j flavor q,
        ‖q‖ ≤ F.adaptedAnnulusRadius → ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n
            (normalizedRescaledDispersionRemainder (F.adaptedShellData y).shell j flavor) q‖ ≤
              A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨A₀, R₀, hA₀, hR₀, hsm, hbound⟩ :=
    F.physicalDressedDispersion_uniformGevreyTwo
  let M := A₀ * R₀ ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  let S := max F.adaptedShellScale.1 1
  let radius := F.adaptedAnnulusRadius
  let B := max (R₀ * S) 1
  let A := A₀ + M * (radius + 1) ^ 2 + M * (radius + 1) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hradius : 0 ≤ radius := F.adaptedAnnulusRadius_pos.le
  have hS : 1 ≤ S := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  have hA : 0 < A := by
    dsimp [A]
    nlinarith [hM, sq_nonneg (radius + 1), hradius, hA₀]
  refine ⟨A, B, hA, lt_of_lt_of_le zero_lt_one hB, ?_⟩
  intro y j flavor q hq n
  let D := F.adaptedShellData y
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsS : s ≤ S := by
    have hsD : s ≤ D.shell.dStar.1 := infraredScale_le_dStar D.shell j
    have hstar : D.shell.dStar.1 = F.adaptedShellScale.1 := rfl
    rw [hstar] at hsD
    dsimp [S]
    exact hsD.trans (le_max_left _ _)
  have hD : D.shell.D = fun k =>
      physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y) k := by
    funext k
    change (F.sourceShellData y).D k = _
    exact congrFun (F.sourceShellData_D_eq y) k
  have hf : ContDiff ℝ ∞ D.shell.D := by
    rw [hD]
    exact hsm y
  have hboundD (m : ℕ) (z : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m D.shell.D z‖ ≤
        A₀ * R₀ ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    rw [hD]
    exact hbound y m z
  have hderiv := (D.shell.hasDifferential flavor).fderiv
  have htaylor := infrared_quadratic_taylor_bound hf M hM.le
    (fun z => by
      have hh := hboundD 2 z
      simpa [M] using hh)
    (D.shell.p flavor) (s • q)
  rw [D.shell.zero, sub_zero, hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at htaylor
  have hq' : ‖q‖ ≤ radius + 1 := by
    dsimp [radius] at hq ⊢
    linarith
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, normalizedRescaledDispersionRemainder,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    change ‖D.shell.D (D.shell.p flavor + infraredScale D.shell j • q) -
      D.shell.differential flavor (infraredScale D.shell j • q)‖ /
        |infraredScale D.shell j| ^ 2 ≤ A
    rw [abs_of_pos hs]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    calc
      _ ≤ M * (s * ‖q‖) ^ 2 := htaylor
      _ ≤ M * (s * (radius + 1)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hq' hs.le) 2
        · exact hM.le
      _ = M * s ^ 2 * (radius + 1) ^ 2 := by ring
      _ ≤ A * s ^ 2 := by
        have hfac : M * (radius + 1) ^ 2 ≤ A := by
          have hother : 0 ≤ A₀ + M * (radius + 1) + 1 := by
            nlinarith [hA₀, hM, hradius]
          dsimp [A]
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hfac (sq_nonneg s)]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, normalizedRescaledDispersionRemainder_fderiv,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hvar := infrared_fderiv_sub_le hf M
      (fun z => by
        have hh := hboundD 2 z
        simpa [M] using hh)
      (D.shell.p flavor) (s • q)
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hvar
    have hlow : s⁻¹ *
        ‖fderiv ℝ D.shell.D (D.shell.p flavor + s • q) - D.shell.differential flavor‖ ≤
        M * (radius + 1) := by
      apply (inv_mul_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ M * s by positivity)]
    norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
    have hcoef : M * (radius + 1) ≤ A := by dsimp [A]; nlinarith
    have hbound' : M * (radius + 1) ≤ A * B := by
      calc
        _ ≤ A := hcoef
        _ ≤ A * B := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hB)]
    exact hlow.trans hbound'
  · let G := fun z : ℝ × ℝ =>
      D.shell.D (D.shell.p flavor + z) - D.shell.differential flavor z
    have hG : ContDiff ℝ ∞ G :=
      (hf.comp (contDiff_const.add contDiff_id)).sub
        (D.shell.differential flavor).contDiff
    have heq : normalizedRescaledDispersionRemainder D.shell j flavor = fun z =>
        ((s : ℂ) ^ 2)⁻¹ • G (s • z) := by
      funext z
      simp only [normalizedRescaledDispersionRemainder, G, localDispersion,
        linearDispersion, smul_eq_mul, div_eq_mul_inv, s]
      ring
    have hGs : ContDiff ℝ ∞ (fun z => G (s • z)) :=
      hG.comp (contDiff_id.const_smul s)
    rw [heq, iteratedFDeriv_const_smul_apply'
      (hGs.contDiffAt.of_le (by simp)), norm_smul,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hG 0 s hs (n + 2) q
    simp only [zero_add] at hdil
    have hhigh : ‖iteratedFDeriv ℝ (n + 2) G (s • q)‖ ≤
        A₀ * R₀ ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
      change ‖iteratedFDeriv ℝ (n + 2)
        (fun z => D.shell.D (D.shell.p flavor + z) - D.shell.differential flavor z)
        (s • q)‖ ≤ _
      have hshift : ContDiff ℝ ∞
          (fun z => D.shell.D (D.shell.p flavor + z)) :=
        hf.comp (contDiff_const.add contDiff_id)
      rw [infrared_iteratedFDeriv_sub_linear_high hshift]
      rw [iteratedFDeriv_comp_add_left]
      exact hboundD _ _
    have hpow : s ^ n ≤ S ^ n := pow_le_pow_left₀ hs.le hsS n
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
      _ ≤ A₀ * R₀ ^ 2 * (R₀ ^ n * S ^ n) *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hcoeff : 0 ≤ A₀ * R₀ ^ 2 * R₀ ^ n := by positivity
        have hh := mul_le_mul_of_nonneg_left hpow hcoeff
        nlinarith [mul_nonneg hcoeff (sq_nonneg (Nat.factorial (n + 2) : ℝ))]
      _ = A₀ * R₀ ^ 2 * (R₀ * S) ^ n *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by rw [mul_pow]
      _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hpowB : (R₀ * S) ^ n ≤ B ^ n :=
          pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
        have hBpow : B ^ n ≤ B ^ (n + 2) := by gcongr; omega
        have hcoef : A₀ * R₀ ^ 2 ≤ A := by
          have hMcoef : A₀ * R₀ ^ 2 ≤ M := by
            dsimp [M]
            norm_num [Nat.factorial]
            nlinarith [sq_nonneg R₀, hA₀]
          have hr : 0 ≤ radius := hradius
          have hradius : 1 ≤ (radius + 1) ^ 2 := by
            nlinarith [sq_nonneg radius]
          dsimp [A]
          have hMr : M ≤ M * (radius + 1) ^ 2 := by
            calc
              M = M * 1 := by ring
              _ ≤ M * (radius + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hradius hM.le
          calc
            _ ≤ M := hMcoef
            _ ≤ M * (radius + 1) ^ 2 := hMr
            _ ≤ M * (radius + 1) ^ 2 +
                (A₀ + M * (radius + 1) + 1) :=
              le_add_of_nonneg_right (by positivity)
            _ = A₀ + M * (radius + 1) ^ 2 + M * (radius + 1) + 1 := by ring
        have hfirst : A₀ * R₀ ^ 2 * (R₀ * S) ^ n ≤ A * B ^ n :=
          mul_le_mul hcoef hpowB (by positivity) (by positivity)
        have hsecond : A * B ^ n ≤ A * B ^ (n + 2) :=
          mul_le_mul_of_nonneg_left hBpow hA.le
        exact mul_le_mul_of_nonneg_right (hfirst.trans hsecond) (by positivity)

end TiltedIsing.Impl.RG

