-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceNode
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-!
# Adapted infrared cutoff covariance bridge

The coordinate-change bridge at §5.4.1 [`sec:infrared-scales`]. The carrier records the
real-reflection, opposite-zero, and linearized-dispersion relations in the source sentence.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped ContDiff FourierTransform Topology

/-- Source data for the adapted infrared coordinates of §5.4.2 [`sec:critical-flow`],
§5.4.1 [`sec:infrared-scales`]. -/
structure AdaptedInfraredCutoffData where
  shell : InfraredShellData
  dispersion_reflection : ∀ k, shell.D (-k) = star (shell.D k)
  opposite_zeros : shell.p 1 = -shell.p 0
  linear_minus_reflection : ∀ q,
    linearDispersion shell 1 q = -star (linearDispersion shell 0 q)
  A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)
  /-- The adapted outer support lies strictly inside both local simple-zero charts; this is the
 chart-radius part (§5.4.1 [`sec:infrared-scales`]). -/
  adapted_chart_margin :
    2 * shell.dStar.1 * ‖A.symm.toContinuousLinearMap‖ <
      min (shellLocalRadius shell.toShellDispersionData 0)
        (shellLocalRadius shell.toShellDispersionData 1)
  /-- The adapted outer support remains within one eighth of the separation of the two zero
 classes, as required (§5.4.1 [`sec:infrared-scales`]). -/
  adapted_separation_margin :
    2 * shell.dStar.1 * ‖A.symm.toContinuousLinearMap‖ <
      momentumTorusDistance (shell.p 0) (shell.p 1) / 8
  linear_plus_coordinates : ∀ q,
    linearDispersion shell 0 q = ((A q).1 : ℂ) + Complex.I * (A q).2
  linear_plus_norm : ∀ q,
    ‖linearDispersion shell 0 q‖ = momentumNorm (A q)

/-- A fixed continuous linear change preserves the Gevrey-2 bounds, with the derivative radius
scaled by its operator norm. -/
theorem isGevreyTwo_comp_continuousLinearMap {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (hf : IsGevreyTwo f) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    IsGevreyTwo (fun q => f (L q)) := by
  rcases hf with ⟨hsm, C, R, hC, hR, hb⟩
  let M : ℝ := max ‖L‖ 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hLM : ‖L‖ ≤ M := le_max_left _ _
  refine ⟨ContDiff.comp_continuousLinearMap (f := f) (g := L) hsm, C, R * M,
    hC, mul_pos hR hM, ?_⟩
  intro n q
  have hfn : ContDiff ℝ (n : ℕ∞ω) f := hsm.of_le (by simp)
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (f := f) (i := n) L hfn q (show (n : ℕ∞ω) ≤ (n : ℕ∞ω) by rfl)
  have hnorm : ‖iteratedFDeriv ℝ n (fun x => f (L x)) q‖ ≤
      ‖iteratedFDeriv ℝ n f (L q)‖ * ‖L‖ ^ n := by
    rw [show (fun x => f (L x)) = f ∘ L by rfl, hcomp]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
      (by simp)
  calc
    ‖iteratedFDeriv ℝ n (fun x => f (L x)) q‖ ≤
        ‖iteratedFDeriv ℝ n f (L q)‖ * ‖L‖ ^ n := hnorm
    _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * M ^ n := by
      apply mul_le_mul
      · exact hb n (L q)
      · exact pow_le_pow_left₀ (norm_nonneg _) hLM n
      · positivity
      · positivity
    _ = C * (R * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [mul_pow]; ring

/-- The adapted radial profile `χ(Aq/s_j)` from §5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def adaptedInfraredCutoff (D : AdaptedInfraredCutoffData) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  D.shell.chi (D.A ((infraredScale D.shell j)⁻¹ • q))

/-- The adapted difference of neighboring radial cutoffs. -/
@[expose] noncomputable def adaptedInfraredShellCutoff (D : AdaptedInfraredCutoffData) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  adaptedInfraredCutoff D j q - adaptedInfraredCutoff D (j + 1) q

/-! The fixed-scale symbol separates the cutoff correction from its dispersion denominator. -/

/-- Difference of adapted and isotropic outer cutoffs at the source outer scale `s₀`. -/
@[expose] noncomputable def adaptedOuterCutoffNumerator (D : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) : ℝ :=
  D.shell.chi (D.A (D.shell.dStar.1⁻¹ • q)) -
    D.shell.chi (D.shell.dStar.1⁻¹ • q)

/-- The actual outer-cutoff covariance symbol
`(χ(Aq/s₀)-χ(q/s₀))/D_ω(q)` (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def adaptedOuterCutoffDifference (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (adaptedOuterCutoffNumerator D q : ℂ) / localDispersion D.shell flavor q

/-- The covariance correction contributed by changing the outer cutoff. It has no shell index,
so it is a fixed-scale term (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def adaptedOuterCutoffCovariance (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation (adaptedOuterCutoffDifference D flavor) x

/-- The actual adapted shell multiplier `f^A_{j,ω}/D_ω`, totalized at zeros of the denominator;
the cutoff numerator vanishes near the chart origin. -/
@[expose] noncomputable def adaptedInfraredShellMultiplier (D : AdaptedInfraredCutoffData)
    (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  if _h : localDispersion D.shell flavor q ≠ 0 then
    (adaptedInfraredShellCutoff D j q : ℂ) / localDispersion D.shell flavor q
  else 0

/-- The adapted shell cutoff in scale-one momentum coordinates. -/
@[expose] noncomputable def adaptedRescaledShellCutoff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  D.shell.chi (D.A q) - D.shell.chi (D.A ((2 : ℝ) • q))

/-- The adapted shell multiplier normalized at its dyadic scale. -/
@[expose] noncomputable def adaptedRescaledShellMultiplier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (infraredScale D.shell j : ℂ) *
    adaptedInfraredShellMultiplier D j flavor (infraredScale D.shell j • q)

/-- The normalized adapted denominator in scale-one momentum coordinates. -/
@[expose] noncomputable def adaptedNormalizedRescaledDispersion
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  localDispersion D.shell flavor (infraredScale D.shell j • q) /
    (infraredScale D.shell j : ℂ)

/-- The scale-one adapted cutoff is the fixed profile `χ(Aq)-χ(2Aq)`. -/
theorem adaptedInfraredShellCutoff_rescale (D : AdaptedInfraredCutoffData) (j : ℕ)
    (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff D j (infraredScale D.shell j • q) =
      adaptedRescaledShellCutoff D j q := by
  have hs : 0 < infraredScale D.shell j := by
    simp [infraredScale, D.shell.dStar.property]
  have hsnext : infraredScale D.shell (j + 1) = infraredScale D.shell j / 2 :=
    infraredScale_succ D.shell j
  rw [adaptedInfraredShellCutoff, adaptedInfraredCutoff,
    adaptedInfraredCutoff, hsnext]
  congr 1
  · congr 1
    simp [smul_smul, ne_of_gt hs]
  · congr 1
    simp [smul_smul, ne_of_gt hs]

/-- The rescaled multiplier has the actual adapted cutoff divided by the full nonlinear
dispersion `D_ω`; the formula holds on the whole carrier, including zeros. -/
theorem adaptedRescaledShellMultiplier_eq_normalized
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedRescaledShellMultiplier D j flavor = fun q =>
      (adaptedRescaledShellCutoff D j q : ℂ) *
        (adaptedNormalizedRescaledDispersion D j flavor q)⁻¹ := by
  funext q
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcut := adaptedInfraredShellCutoff_rescale D j q
  rw [adaptedRescaledShellMultiplier, adaptedNormalizedRescaledDispersion,
    adaptedInfraredShellMultiplier, hcut]
  change s * (if h : localDispersion D.shell flavor (s • q) ≠ 0 then
      ((adaptedRescaledShellCutoff D j q : ℂ) /
        localDispersion D.shell flavor (s • q)) else 0) = _
  by_cases h : localDispersion D.shell flavor (s • q) = 0
  · simp [h, s]
  · have hne : localDispersion D.shell flavor (s • q) ≠ 0 := fun he => h he
    rw [dif_pos hne]
    change (s : ℂ) *
        ((adaptedRescaledShellCutoff D j q : ℂ) /
          localDispersion D.shell flavor (s • q)) =
      (adaptedRescaledShellCutoff D j q : ℂ) *
        (localDispersion D.shell flavor (s • q) / (s : ℂ))⁻¹
    field_simp [hsC, hne]

/-- The normalized nonlinear dispersion has uniform all-order derivatives on each fixed
product-norm ball. This is the rescaled Gevrey estimate with the ball radius retained as a
parameter, so it can be used on the image of an adapted annulus. -/
private theorem adaptedNormalizedDispersion_uniform_derivatives
    (D : AdaptedInfraredCutoffData) (radius : ℝ) (hradius : 0 ≤ radius) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q, ‖q‖ ≤ radius → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (adaptedNormalizedRescaledDispersion D j flavor) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hf, A, B, hA, hB, hbound⟩ := D.shell.D_gevreyTwo
  let S : ℝ := max D.shell.dStar.1 1
  have hS : 1 ≤ S := le_max_right _ _
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  refine ⟨A + A * B * radius, B * S, by positivity, mul_pos hB hSpos, ?_⟩
  intro j flavor q hq n
  let s := infraredScale D.shell j
  have hs : 0 < s := by dsimp [s, infraredScale]; exact div_pos D.shell.dStar.property (by positivity)
  have hsS : s ≤ S := (infraredScale_le_dStar D.shell j).trans (le_max_left _ _)
  let H : ℝ × ℝ → ℂ := fun y => D.shell.D (D.shell.p flavor + s • y)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add (contDiff_id.const_smul s))
  have heq : adaptedNormalizedRescaledDispersion D j flavor = fun y =>
      (s : ℂ)⁻¹ • H y := by
    funext y
    simp [adaptedNormalizedRescaledDispersion, localDispersion, H, s,
      smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq, iteratedFDeriv_const_smul_apply'
    (hH.contDiffAt.of_le (by simp)), norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, one_pow, mul_one]
    have hder : ∀ y : ℝ × ℝ, ‖fderiv ℝ D.shell.D y‖ ≤ A * B := by
      intro y
      simpa [norm_iteratedFDeriv_one] using hbound 1 y
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Set.univ) (fun y _ => hf.differentiable (by simp) y)
      (fun y _ => hder y) convex_univ (Set.mem_univ (D.shell.p flavor))
      (Set.mem_univ (D.shell.p flavor + s • q))
    rw [D.shell.zero, sub_zero, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs] at hlip
    have hHbound : ‖H q‖ ≤ (A * B) * s * radius := by
      dsimp [H]
      calc
        _ ≤ A * B * (s * ‖q‖) := hlip
        _ ≤ A * B * (s * radius) := by gcongr
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left hHbound (inv_nonneg.mpr hs.le)
    have hcancel : s⁻¹ * ((A * B) * s * radius) = A * B * radius := by field_simp
    rw [hcancel] at h
    change s⁻¹ * ‖H q‖ ≤ A + A * B * radius
    linarith
  | succ n =>
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hf
      (D.shell.p flavor) s hs (n + 1) q
    have hraw : ‖iteratedFDeriv ℝ (n + 1) H q‖ ≤
        (A * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1) :=
      hdil.trans (mul_le_mul_of_nonneg_right (hbound _ _) (by positivity))
    have hpow : s ^ n ≤ S ^ (n + 1) :=
      (pow_le_pow_left₀ hs.le hsS n).trans (pow_le_pow_right₀ hS (by omega))
    calc
      _ ≤ s⁻¹ * ((A * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hs.le)
      _ = A * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * s ^ n := by
        rw [pow_succ]; field_simp; ring
      _ ≤ A * B ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ^ 2 * S ^ (n + 1) := by
        gcongr
      _ ≤ (A + A * B * radius) * (B * S) ^ (n + 1) *
          (Nat.factorial (n + 1) : ℝ) ^ 2 := by
        rw [mul_pow]
        have : A ≤ A + A * B * radius := le_add_of_nonneg_right (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right this
          (show 0 ≤ B ^ (n + 1) * S ^ (n + 1) *
            (Nat.factorial (n + 1) : ℝ) ^ 2 by positivity)]

/-- The adapted shell annulus stays in both simple-zero charts and has a uniform lower
bound for the actual normalized nonlinear denominator. -/
theorem adaptedNormalizedDispersion_uniform_lower
    (D : AdaptedInfraredCutoffData) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j flavor q,
      1 / 2 ≤ momentumNorm (D.A q) → momentumNorm (D.A q) ≤ 2 →
        δ ≤ ‖adaptedNormalizedRescaledDispersion D j flavor q‖ := by
  let c := min (shellLocalConstant D.shell.toShellDispersionData 0)
    (shellLocalConstant D.shell.toShellDispersionData 1)
  let K := 2 * Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖)
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (shellLocalRadius_spec D.shell.toShellDispersionData 0).2.1
      (shellLocalRadius_spec D.shell.toShellDispersionData 1).2.1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c / K, div_pos hc hK, ?_⟩
  intro j flavor q hlow hupp
  let s := infraredScale D.shell j
  let q₀ := s • q
  let r := shellLocalRadius D.shell.toShellDispersionData flavor
  have hs : 0 < s := by dsimp [s, infraredScale]; exact div_pos D.shell.dStar.property (by positivity)
  have hsle : s ≤ D.shell.dStar.1 := infraredScale_le_dStar D.shell j
  have hAq : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ := D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr
        exact momentumProductNorm_le _
  have hqball : q₀ ∈ Metric.ball (0 : ℝ × ℝ) r := by
    have hnorm : ‖q₀‖ = s * ‖q‖ := by
      dsimp [q₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hle : s * ‖q‖ ≤ 2 * D.shell.dStar.1 *
        ‖D.A.symm.toContinuousLinearMap‖ := by
      calc
        s * ‖q‖ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * 2) := by
          apply mul_le_mul_of_nonneg_left _ hs.le
          exact le_trans hAq (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
        _ ≤ D.shell.dStar.1 * (‖D.A.symm.toContinuousLinearMap‖ * 2) :=
          mul_le_mul_of_nonneg_right hsle (by positivity)
        _ = 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ := by ring
    have hle₀ : ‖q₀‖ ≤ 2 * D.shell.dStar.1 *
        ‖D.A.symm.toContinuousLinearMap‖ := by rw [hnorm]; exact hle
    have hstrict : 2 * D.shell.dStar.1 * ‖D.A.symm.toContinuousLinearMap‖ < r := by
      fin_cases flavor
      · dsimp [r]
        exact lt_of_lt_of_le D.adapted_chart_margin (min_le_left _ _)
      · dsimp [r]
        exact lt_of_lt_of_le D.adapted_chart_margin (min_le_right _ _)
    have hnormlt : ‖q₀‖ < r := lt_of_le_of_lt hle₀ hstrict
    simpa [Metric.mem_ball, dist_zero_right] using hnormlt
  have hspec := shellLocalRadius_spec D.shell.toShellDispersionData flavor
  have hcLE : c ≤ shellLocalConstant D.shell.toShellDispersionData flavor := by
    fin_cases flavor <;> simp [c]
  have hlocal := hspec.2.2 q₀ hqball
  have hlinearA : momentumNorm (D.A q₀) = s * momentumNorm (D.A q) := by
    rw [show D.A q₀ = s • D.A q by
      dsimp [q₀]
      exact D.A.map_smul s q]
    exact momentumNorm_scale (D.A q) s hs
  have hlinear : ‖linearDispersion D.shell flavor q₀‖ =
      momentumNorm (D.A q₀) := by
    fin_cases flavor
    · exact D.linear_plus_norm q₀
    · change ‖linearDispersion D.shell 1 q₀‖ = momentumNorm (D.A q₀)
      rw [D.linear_minus_reflection q₀, norm_neg, norm_star]
      exact D.linear_plus_norm q₀
  have hAupper : momentumNorm (D.A q₀) ≤
      Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) * momentumNorm q₀ := by
    calc
      momentumNorm (D.A q₀) ≤ Real.sqrt 2 * ‖D.A q₀‖ :=
        momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ Real.sqrt 2 * (‖D.A.toContinuousLinearMap‖ * ‖q₀‖) := by
        gcongr
        exact D.A.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) * momentumNorm q₀ := by
        have hprod : ‖q₀‖ ≤ momentumNorm q₀ := momentumProductNorm_le q₀
        have hAop : ‖D.A.toContinuousLinearMap‖ ≤ 1 + ‖D.A.toContinuousLinearMap‖ := by
          linarith [norm_nonneg D.A.toContinuousLinearMap]
        calc
          _ ≤ Real.sqrt 2 * (‖D.A.toContinuousLinearMap‖ * momentumNorm q₀) := by
            gcongr
          _ ≤ Real.sqrt 2 * ((1 + ‖D.A.toContinuousLinearMap‖) * momentumNorm q₀) := by
            have hmul := mul_le_mul_of_nonneg_right hAop (momentumNorm_nonneg q₀)
            exact mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 2)
          _ = _ := by ring
  have hscaledLower : c * momentumNorm q₀ ≤ ‖localDispersion D.shell flavor q₀‖ := by
    exact (mul_le_mul_of_nonneg_right hcLE (momentumNorm_nonneg q₀)).trans hlocal.1
  have hden : c * (s * momentumNorm (D.A q)) ≤
      Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) *
        ‖localDispersion D.shell flavor q₀‖ := by
    rw [← hlinearA]
    calc
      c * momentumNorm (D.A q₀) ≤
          c * (Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) * momentumNorm q₀) := by
        gcongr
      _ ≤ Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) *
          ‖localDispersion D.shell flavor q₀‖ := by
        have hcoeff : 0 ≤ Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) := by positivity
        have := mul_le_mul_of_nonneg_left hscaledLower hcoeff
        nlinarith [this]
  have hsC : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  change c / K ≤ ‖localDispersion D.shell flavor q₀ / (s : ℂ)‖
  rw [norm_div, hsC]
  have hpos : 0 < s := hs
  rw [le_div_iff₀ hpos]
  have hK0 : 0 < Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) := by positivity
  have hscaled : c * s / 2 ≤
      Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖) *
        ‖localDispersion D.shell flavor q₀‖ := by
    have hlow' : s / 2 ≤ s * momentumNorm (D.A q) := by nlinarith
    have := mul_le_mul_of_nonneg_left hlow' hc.le
    nlinarith [hden]
  have hratio : c * s / (2 *
      (Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖))) ≤
      ‖localDispersion D.shell flavor q₀‖ := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hK0)).2
    nlinarith [hscaled]
  dsimp [K]
  calc
    c / (2 * Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖)) * s =
        c * s / (2 * (Real.sqrt 2 * (1 + ‖D.A.toContinuousLinearMap‖))) := by ring
    _ ≤ ‖localDispersion D.shell flavor q₀‖ := hratio

/-- The scale-one adapted shell cutoff is the radial shell profile after applying `A`. -/
private theorem adaptedRescaledShellCutoff_eq_profile (D : AdaptedInfraredCutoffData)
    (j : ℕ) : adaptedRescaledShellCutoff D j =
      fun q => rescaledInfraredShellCutoff D.shell 0 (D.A q) := by
  funext q
  rw [rescaledInfraredShellCutoff, infraredShellCutoff_scale_eq]
  change D.shell.chi (D.A q) - D.shell.chi (D.A ((2 : ℝ) • q)) = _
  rw [D.A.map_smul 2 q]
  have htwo : (2 * (D.A q).1, 2 * (D.A q).2) = (2 : ℝ) • D.A q := by
    ext <;> simp
  rw [← htwo]

/-- The adapted scale-one cutoff is even and uniformly Gevrey, with constants depending on the
fixed coordinate map. -/
theorem adaptedRescaledShellCutoff_isGevreyTwo
    (D : AdaptedInfraredCutoffData) (j : ℕ) :
    IsGevreyTwo (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) := by
  have hrad := isGevreyTwo_ofReal (rescaledInfraredShellCutoff_isGevreyTwo D.shell 0)
  have hcomp := isGevreyTwo_comp_continuousLinearMap
    (fun y => (rescaledInfraredShellCutoff D.shell 0 y : ℂ)) hrad
      D.A.toContinuousLinearMap
  have heq : (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) =
      fun q => (rescaledInfraredShellCutoff D.shell 0 (D.A q) : ℂ) := by
    funext q
    exact congrArg Complex.ofReal (congrFun (adaptedRescaledShellCutoff_eq_profile D j) q)
  rw [heq]
  exact hcomp

/-- A nonzero adapted shell cutoff lies in its closed elliptic annulus. -/
theorem adaptedRescaledShellCutoff_window (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ) (hcut : adaptedRescaledShellCutoff D j q ≠ 0) :
    1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 := by
  have hprofile := congrFun (adaptedRescaledShellCutoff_eq_profile D j) q
  rw [hprofile] at hcut
  constructor
  · by_contra hlow
    have hlow' : momentumNorm (D.A q) ≤ 1 / 2 := le_of_not_ge hlow
    have hfirst : momentumNorm (D.A q) ≤ 1 := by linarith
    have hscale : momentumNorm ((2 : ℝ) • D.A q) =
        2 * momentumNorm (D.A q) := by
      change momentumNorm (2 * (D.A q).1, 2 * (D.A q).2) = _
      exact momentumNorm_scale (D.A q) 2 (by norm_num)
    have hsecond : momentumNorm ((2 : ℝ) • D.A q) ≤ 1 := by
      rw [hscale]
      nlinarith
    have hχ₁ := D.shell.chi_one (D.A q) hfirst
    have hχ₂ := D.shell.chi_one ((2 : ℝ) • D.A q) hsecond
    have hzero : rescaledInfraredShellCutoff D.shell 0 (D.A q) = 0 := by
      rw [rescaledInfraredShellCutoff, infraredShellCutoff_scale_eq]
      have htwo : (2 * (D.A q).1, 2 * (D.A q).2) = (2 : ℝ) • D.A q := by
        ext <;> simp
      rw [hχ₁, htwo, hχ₂]
      ring
    exact (hcut hzero).elim
  · by_contra hlarge
    have hlarge' : 2 ≤ momentumNorm (D.A q) := le_of_not_ge hlarge
    have hscale : momentumNorm ((2 : ℝ) • D.A q) =
        2 * momentumNorm (D.A q) := by
      change momentumNorm (2 * (D.A q).1, 2 * (D.A q).2) = _
      exact momentumNorm_scale (D.A q) 2 (by norm_num)
    have hfirst := D.shell.chi_zero (D.A q) hlarge'
    have hsecond : 2 ≤ momentumNorm ((2 : ℝ) • D.A q) := by
      rw [hscale]
      nlinarith
    have hχ₂ := D.shell.chi_zero ((2 : ℝ) • D.A q) hsecond
    have hzero : rescaledInfraredShellCutoff D.shell 0 (D.A q) = 0 := by
      rw [rescaledInfraredShellCutoff, infraredShellCutoff_scale_eq]
      have htwo : (2 * (D.A q).1, 2 * (D.A q).2) = (2 : ℝ) • D.A q := by
        ext <;> simp
      rw [hfirst, htwo, hχ₂]
      ring
    exact (hcut hzero).elim

/-- Nonzero values of the actual rescaled adapted multiplier have elliptic-annulus support. -/
theorem adaptedRescaledShellMultiplier_ne_zero_implies_window
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (h : adaptedRescaledShellMultiplier D j flavor q ≠ 0) :
    1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 := by
  rw [adaptedRescaledShellMultiplier_eq_normalized] at h
  have hcut : adaptedRescaledShellCutoff D j q ≠ 0 := by
    intro hz
    apply h
    simp [hz]
  exact adaptedRescaledShellCutoff_window D j q hcut

/-- Uniform coordinate Gevrey bounds for the actual normalized denominator on the adapted
annulus. The ball radius is controlled by `‖A⁻¹‖`; the lower bound is controlled by `‖A‖`. -/
theorem adaptedNormalizedDispersion_inverse_uniform_jets
    (D : AdaptedInfraredCutoffData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q,
      1 / 2 ≤ momentumNorm (D.A q) → momentumNorm (D.A q) ≤ 2 → ∀ a b : ℕ,
      ‖shellMultiPartial (fun y =>
          (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let radius := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hradius : 0 ≤ radius := by dsimp [radius]; positivity
  obtain ⟨A₀, B₀, hA₀, hB₀, hderiv⟩ :=
    adaptedNormalizedDispersion_uniform_derivatives D radius hradius
  obtain ⟨δ, hδ, hlower⟩ := adaptedNormalizedDispersion_uniform_lower D
  refine ⟨δ⁻¹, 4 * B₀ * (1 + δ⁻¹ * A₀), by positivity, by positivity, ?_⟩
  intro j flavor q hlow hupp
  let f := adaptedNormalizedRescaledDispersion D j flavor
  let U := {x | f x ≠ 0}
  have hf : ContDiff ℝ ∞ f := by
    exact normalizedRescaledLocalDispersion_contDiff D.shell j flavor
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr
        exact momentumProductNorm_le _
  have hqball : ‖q‖ ≤ radius := by
    dsimp [radius]
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
        le_trans hqnorm (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
      _ = 2 * ‖D.A.symm.toContinuousLinearMap‖ := by ring
      _ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hmem : q ∈ U := by
    change f q ≠ 0
    exact norm_pos_iff.mp (hδ.trans_le (hlower j flavor q hlow hupp))
  apply shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx)
    q hmem δ A₀ B₀ hδ hA₀ hB₀ (hlower j flavor q hlow hupp)
  intro a b
  exact (shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hmem a b).trans
    (hderiv j flavor q hqball (a + b))

/-- The closed elliptic shell in the rescaled adapted coordinates. -/
private def adaptedRescaledAnnulus (D : AdaptedInfraredCutoffData) : Set (ℝ × ℝ) :=
  {q | 1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2}

private theorem adaptedRescaledAnnulus_isClosed (D : AdaptedInfraredCutoffData) :
    IsClosed (adaptedRescaledAnnulus D) := by
  have hc : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    unfold momentumNorm
    fun_prop
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

/-- Outside the elliptic annulus the adapted profile vanishes. -/
private theorem adaptedRescaledShellCutoff_eq_zero_of_not_mem
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℝ × ℝ}
    (hq : q ∉ adaptedRescaledAnnulus D) : adaptedRescaledShellCutoff D j q = 0 := by
  by_contra hne
  exact hq (adaptedRescaledShellCutoff_window D j q hne)

/-- The totalized adapted rescaled multiplier is smooth: the denominator is nonzero on the
elliptic annulus, while the numerator vanishes on its open complement. -/
theorem adaptedRescaledShellMultiplier_contDiff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) := by
  let f := adaptedNormalizedRescaledDispersion D j flavor
  let U := {q | f q ≠ 0}
  let V := (adaptedRescaledAnnulus D)ᶜ
  have hf : ContDiff ℝ ∞ f := normalizedRescaledLocalDispersion_contDiff D.shell j flavor
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hV : IsOpen V := adaptedRescaledAnnulus_isClosed D |>.isOpen_compl
  have hcut : ContDiff ℝ ∞ (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) :=
    (adaptedRescaledShellCutoff_isGevreyTwo D j).1
  have hOnU : ContDiffOn ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) U := by
    have hinv : ContDiffOn ℝ ∞ (fun q => (f q)⁻¹) U :=
      hf.contDiffOn.inv (fun _ hq => hq)
    have hp := hcut.contDiffOn.mul hinv
    apply hp.congr
    intro q hq
    rw [adaptedRescaledShellMultiplier_eq_normalized]
  have hOnV : ContDiffOn ℝ ∞ (adaptedRescaledShellMultiplier D j flavor) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    rw [adaptedRescaledShellMultiplier_eq_normalized]
    simp [adaptedRescaledShellCutoff_eq_zero_of_not_mem D j hq]
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hq : q ∈ adaptedRescaledAnnulus D
      · left
        change f q ≠ 0
        obtain ⟨δ, hδ, hlower⟩ := adaptedNormalizedDispersion_uniform_lower D
        exact norm_pos_iff.mp (hδ.trans_le (hlower j flavor q hq.1 hq.2))
      · exact Or.inr hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hU hV

/-- Uniform factorial-square coordinate jets for every actual rescaled adapted shell. -/
theorem adaptedRescaledShellMultiplier_uniform_coordinate_jets
    (D : AdaptedInfraredCutoffData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q a b,
      ‖shellMultiPartial (adaptedRescaledShellMultiplier D j flavor) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  have hcutSmooth := (adaptedRescaledShellCutoff_isGevreyTwo D 0).1
  obtain ⟨Ccut, Rcut, hCcut, hRcut, hcutjet⟩ :=
    (adaptedRescaledShellCutoff_isGevreyTwo D 0).2
  obtain ⟨Cinv, Rinv, hCinv, hRinv, hinv⟩ :=
    adaptedNormalizedDispersion_inverse_uniform_jets D
  let S := max Rcut Rinv
  have hS : 0 < S := lt_of_lt_of_le hRcut (le_max_left _ _)
  refine ⟨Ccut * Cinv, 2 * S, mul_pos hCcut hCinv, by positivity, ?_⟩
  intro j flavor q a b
  by_cases hq : q ∈ adaptedRescaledAnnulus D
  · have hprofile : adaptedRescaledShellCutoff D j = adaptedRescaledShellCutoff D 0 := by
      rfl
    let f := adaptedNormalizedRescaledDispersion D j flavor
    let U := {x | f x ≠ 0}
    have hf : ContDiff ℝ ∞ f := normalizedRescaledLocalDispersion_contDiff D.shell j flavor
    have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
    have hmem : q ∈ U := by
      change f q ≠ 0
      obtain ⟨δ, hδ, hlower⟩ := adaptedNormalizedDispersion_uniform_lower D
      exact norm_pos_iff.mp (hδ.trans_le (hlower j flavor q hq.1 hq.2))
    rw [adaptedRescaledShellMultiplier_eq_normalized]
    apply shellMultiPartial_mul_gevreyTwo_bound hU
      hcutSmooth.contDiffOn (hf.contDiffOn.inv (fun _ hx => hx))
      q hmem Ccut Cinv S hCcut.le hCinv.le hS.le
    · intro u v
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcutSmooth.contDiffOn q
        (Set.mem_univ q) u v).trans
          (hcutjet (u + v) q |>.trans (by gcongr; exact le_max_left _ _))
    · intro u v
      exact (hinv j flavor q hq.1 hq.2 u v).trans (by gcongr; exact le_max_right _ _)
  · have hclosed := adaptedRescaledAnnulus_isClosed D
    have hnear : adaptedRescaledShellMultiplier D j flavor =ᶠ[𝓝 q]
        (fun _ : ℝ × ℝ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
      rw [adaptedRescaledShellMultiplier_eq_normalized]
      simp [adaptedRescaledShellCutoff_eq_zero_of_not_mem D j hy]
    have hzero : shellMultiPartial (adaptedRescaledShellMultiplier D j flavor) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

/-- The original momentum symbol is the dilation of its adapted normalized shell symbol. -/
theorem adaptedInfraredShellMultiplier_eq_rescaled
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedInfraredShellMultiplier D j flavor = fun q =>
      (infraredScale D.shell j : ℂ)⁻¹ *
        adaptedRescaledShellMultiplier D j flavor
          ((infraredScale D.shell j)⁻¹ • q) := by
  funext q
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcancel : s • (s⁻¹ • q) = q := by
    ext <;> simp [smul_smul, ne_of_gt hs]
  have hscale : adaptedRescaledShellMultiplier D j flavor (s⁻¹ • q) =
      (s : ℂ) * adaptedInfraredShellMultiplier D j flavor q := by
    change (s : ℂ) * adaptedInfraredShellMultiplier D j flavor
      (s • (s⁻¹ • q)) = _
    rw [hcancel]
  change adaptedInfraredShellMultiplier D j flavor q =
    (s : ℂ)⁻¹ * adaptedRescaledShellMultiplier D j flavor (s⁻¹ • q)
  rw [hscale]
  field_simp [hsC]

/-- The actual adapted momentum symbol is compactly supported in the dilated elliptic shell. -/
theorem adaptedInfraredShellMultiplier_hasCompactSupport
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    HasCompactSupport (adaptedInfraredShellMultiplier D j flavor) := by
  let s := infraredScale D.shell j
  let R := 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hR : 0 < R := by dsimp [R]; positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro q hq
  have hqne : adaptedInfraredShellMultiplier D j flavor q ≠ 0 :=
    Function.mem_support.mp hq
  have hy : adaptedRescaledShellMultiplier D j flavor (s⁻¹ • q) ≠ 0 := by
    rw [adaptedRescaledShellMultiplier]
    change (s : ℂ) * adaptedInfraredShellMultiplier D j flavor
      (s • (s⁻¹ • q)) ≠ 0
    have hcancel : s • (s⁻¹ • q) = q := by
      ext <;> simp [smul_smul, ne_of_gt hs]
    rw [hcancel]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hqne
  have hwindow := adaptedRescaledShellMultiplier_ne_zero_implies_window D j flavor
    (s⁻¹ • q) hy
  have hAqnorm : ‖s⁻¹ • q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ *
      momentumNorm (D.A (s⁻¹ • q)) := by
    calc
      ‖s⁻¹ • q‖ = ‖D.A.symm (D.A (s⁻¹ • q))‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A (s⁻¹ • q)‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A (s⁻¹ • q)) := by
        gcongr
        exact momentumProductNorm_le _
  have hqscale : ‖q‖ = s * ‖s⁻¹ • q‖ := by
    have hcancel : s • (s⁻¹ • q) = q := by
      ext <;> simp [smul_smul, ne_of_gt hs]
    calc
      ‖q‖ = ‖s • (s⁻¹ • q)‖ := by rw [hcancel]
      _ = s * ‖s⁻¹ • q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hbound : ‖q‖ ≤ R := by
    rw [hqscale]
    dsimp [R]
    calc
      s * ‖s⁻¹ • q‖ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * 2) := by
        exact mul_le_mul_of_nonneg_left
          (le_trans hAqnorm (mul_le_mul_of_nonneg_left hwindow.2 (norm_nonneg _))) hs.le
      _ ≤ 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
        have hle := le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1
        nlinarith [mul_nonneg hs.le (norm_nonneg D.A.symm.toContinuousLinearMap)]
  simpa [Metric.mem_closedBall, dist_zero_right] using hbound

theorem adaptedInfraredShellMultiplier_contDiff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedInfraredShellMultiplier D j flavor) := by
  rw [adaptedInfraredShellMultiplier_eq_rescaled]
  let s := infraredScale D.shell j
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => s⁻¹ • q) :=
    contDiff_id.const_smul _
  have hG := adaptedRescaledShellMultiplier_contDiff D j flavor
  exact (hG.comp hmap).const_smul ((s : ℂ)⁻¹)

/-- The adapted covariance derivatives rescale exactly like the source shell derivatives. -/
theorem adaptedInfraredShellCovarianceInterpolation_multiPartial_rescale
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial
      (shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor)) (a, b) x =
      (infraredScale D.shell j : ℂ) ^ (1 + (a + b)) *
        shellInverseFourierInterpolation
          (fun q => infraredMomentumPower a b q *
            adaptedRescaledShellMultiplier D j flavor q)
          (infraredScale D.shell j • x) := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hmult := adaptedInfraredShellMultiplier_contDiff D j flavor
  have hcompact := adaptedInfraredShellMultiplier_hasCompactSupport D j flavor
  change shellMultiPartial
    (shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor)) (a, b) x = _
  rw [shellInverseFourierInterpolation_multiPartial hmult hcompact,
    shellInverseFourierInterpolation_momentum_rescale _ _ hs]
  have heq : (fun q => infraredMomentumPower a b q *
      adaptedRescaledShellMultiplier D j flavor q) =
      fun q => (s : ℂ) *
        (infraredMomentumPower a b q *
          adaptedInfraredShellMultiplier D j flavor (s • q)) := by
    funext q
    change infraredMomentumPower a b q *
        ((s : ℂ) * adaptedInfraredShellMultiplier D j flavor (s • q)) = _
    ring
  rw [heq, shellInverseFourierInterpolation_const_mul]
  ring

/-- Inverse-Fourier interpolation of the actual adapted shell covariance multiplier. -/
@[expose] noncomputable def adaptedInfraredShellCovarianceInterpolation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor) x

/-- Lattice covariance obtained by sampling the adapted shell multiplier. -/
@[expose] noncomputable def adaptedInfraredShellCovariance
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  shellInverseFourier (adaptedInfraredShellMultiplier D j flavor) x

private noncomputable def adaptedOuterPlateauRadius (D : AdaptedInfraredCutoffData) : ℝ :=
  D.shell.dStar.1 / (4 * max ‖D.A.toContinuousLinearMap‖ 1)

private theorem adaptedOuterPlateauRadius_pos (D : AdaptedInfraredCutoffData) :
    0 < adaptedOuterPlateauRadius D := by
  unfold adaptedOuterPlateauRadius
  exact div_pos D.shell.dStar.property (by positivity)

/-- The two outer cutoffs both equal one near zero, so their difference is supported away from
the simple zero of the dispersion. -/
private theorem adaptedOuterCutoffNumerator_eq_zero_of_small
    (D : AdaptedInfraredCutoffData) {q : ℝ × ℝ}
    (hq : ‖q‖ < adaptedOuterPlateauRadius D) :
    adaptedOuterCutoffNumerator D q = 0 := by
  let s := D.shell.dStar.1
  let M := max ‖D.A.toContinuousLinearMap‖ 1
  let z := s⁻¹ • q
  have hs : 0 < s := D.shell.dStar.property
  have hM : 0 < M := by dsimp [M]; positivity
  have hMone : 1 ≤ M := le_max_right _ _
  have hAM : ‖D.A.toContinuousLinearMap‖ ≤ M := le_max_left _ _
  have hz : ‖z‖ < 1 / (4 * M) := by
    have hq' : ‖q‖ < s / (4 * M) := by simpa [adaptedOuterPlateauRadius, s, M] using hq
    have hnorm : ‖z‖ = ‖q‖ / s := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      simp [div_eq_mul_inv, mul_comm]
    rw [hnorm]
    apply (div_lt_iff₀ hs).2
    calc
      ‖q‖ < s / (4 * M) := hq'
      _ = (1 / (4 * M)) * s := by ring
  have hbase : 4 * M * ‖z‖ < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4 * M)).1 hz
    nlinarith
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hAz : momentumNorm (D.A z) < 1 := by
    have hop : ‖D.A.toContinuousLinearMap z‖ ≤ ‖D.A.toContinuousLinearMap‖ * ‖z‖ :=
      D.A.toContinuousLinearMap.le_opNorm z
    calc
      momentumNorm (D.A z) ≤ Real.sqrt 2 * ‖D.A z‖ :=
        momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * (M * ‖z‖) := by
        calc
          _ ≤ Real.sqrt 2 * (‖D.A.toContinuousLinearMap‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
          _ ≤ 2 * (M * ‖z‖) := by gcongr
      _ < 1 := by nlinarith [hbase]
  have hzsmall : momentumNorm z < 1 := by
    calc
      momentumNorm z ≤ Real.sqrt 2 * ‖z‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * ‖z‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
      _ < 1 := by
        have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * M)).1 hz
        nlinarith [hMone]
  have hchiA : D.shell.chi (D.A z) = 1 :=
    D.shell.chi_one _ hAz.le
  have hchi : D.shell.chi z = 1 := D.shell.chi_one _ hzsmall.le
  have hqarg : (s⁻¹ : ℝ) • q = z := rfl
  change D.shell.chi (D.A ((D.shell.dStar.1)⁻¹ • q)) -
    D.shell.chi ((D.shell.dStar.1)⁻¹ • q) = 0
  rw [show D.A ((D.shell.dStar.1)⁻¹ • q) = D.A z by
    simpa [s] using congrArg D.A hqarg, hqarg, hchiA, hchi]
  ring

/-- Outside a fixed compact ball both outer cutoffs vanish. -/
private theorem adaptedOuterCutoffNumerator_eq_zero_of_large
    (D : AdaptedInfraredCutoffData) {q : ℝ × ℝ}
    (hq : 2 * D.shell.dStar.1 * max ‖D.A.symm.toContinuousLinearMap‖ 1 < ‖q‖) :
    adaptedOuterCutoffNumerator D q = 0 := by
  let s := D.shell.dStar.1
  let z := s⁻¹ • q
  have hs : 0 < s := D.shell.dStar.property
  have hA : D.shell.chi (D.A z) = 0 := by
    by_contra hne
    have hz : momentumNorm (D.A z) < 2 := lt_of_not_ge (fun h => hne (D.shell.chi_zero _ h))
    have hqeq : q = s • D.A.symm (D.A z) := by
      calc
        q = s • z := by
          dsimp [z]
          simp [smul_smul, ne_of_gt hs]
        _ = s • D.A.symm (D.A z) := by rw [D.A.symm_apply_apply]
    have hqnorm : ‖q‖ ≤ s * ‖D.A.symm.toContinuousLinearMap‖ *
        momentumNorm (D.A z) := by
      rw [hqeq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      calc
        s * ‖D.A.symm (D.A z)‖ ≤
            s * (‖D.A.symm.toContinuousLinearMap‖ * ‖D.A z‖) :=
          mul_le_mul_of_nonneg_left
            (D.A.symm.toContinuousLinearMap.le_opNorm _) hs.le
        _ ≤ s * (‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A z)) := by
          gcongr
          exact momentumProductNorm_le _
        _ = s * ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A z) := by ring
    have hqR : ‖q‖ ≤ 2 * s * ‖D.A.symm.toContinuousLinearMap‖ := by
      calc
        _ ≤ s * ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A z) := hqnorm
        _ ≤ s * ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
          mul_le_mul_of_nonneg_left hz.le (by positivity)
        _ = 2 * s * ‖D.A.symm.toContinuousLinearMap‖ := by ring
    have hmax : ‖D.A.symm.toContinuousLinearMap‖ ≤
        max ‖D.A.symm.toContinuousLinearMap‖ 1 := le_max_left _ _
    have hle : 2 * s * ‖D.A.symm.toContinuousLinearMap‖ ≤
        2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by gcongr
    linarith
  have hbase : D.shell.chi z = 0 := by
    by_contra hne
    have hz : momentumNorm z < 2 := lt_of_not_ge (fun h => hne (D.shell.chi_zero _ h))
    have hqnorm : ‖q‖ ≤ s * momentumNorm z := by
      have hqeq : q = s • z := by
        dsimp [z]
        simp [smul_smul, ne_of_gt hs]
      rw [hqeq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le
    have hle : s * momentumNorm z ≤ 2 * s := by nlinarith [hz.le]
    have hmax : 1 ≤ max ‖D.A.symm.toContinuousLinearMap‖ 1 := le_max_right _ _
    have hsle : 2 * s ≤ 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * s)]
    linarith
  have hqarg : (D.shell.dStar.1)⁻¹ • q = z := rfl
  change D.shell.chi (D.A ((D.shell.dStar.1)⁻¹ • q)) -
    D.shell.chi ((D.shell.dStar.1)⁻¹ • q) = 0
  rw [show D.A ((D.shell.dStar.1)⁻¹ • q) = D.A z by exact congrArg D.A hqarg,
    hqarg, hA, hbase]
  ring

private theorem momentumNorm_pos_of_ne_zero {q : ℝ × ℝ} (hq : q ≠ 0) :
    0 < momentumNorm q := by
  have hnonneg := momentumNorm_nonneg q
  by_contra hn
  have hz : momentumNorm q = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  have hroot : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) = 0 := by
    simpa [momentumNorm] using hz
  have hsq : (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by rw [hroot] at hsq; linarith
  have h1sq : q.1 ^ 2 = 0 := by nlinarith [sq_nonneg q.2]
  have h2sq : q.2 ^ 2 = 0 := by nlinarith [sq_nonneg q.1]
  have h1 : q.1 = 0 := (sq_eq_zero_iff).mp h1sq
  have h2 : q.2 = 0 := (sq_eq_zero_iff).mp h2sq
  apply hq
  exact Prod.ext h1 h2

theorem adaptedOuterCutoffDifference_contDiff
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedOuterCutoffDifference D flavor) := by
  let s := D.shell.dStar.1
  let r := min (shellLocalRadius D.shell.toShellDispersionData 0)
    (shellLocalRadius D.shell.toShellDispersionData 1)
  let R := 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1
  let δ := adaptedOuterPlateauRadius D
  let U : Set (ℝ × ℝ) := Metric.ball 0 r ∩ {q | q ≠ 0}
  let V : Set (ℝ × ℝ) := Metric.ball 0 δ ∪ {q | R < ‖q‖}
  have hs : 0 < s := D.shell.dStar.property
  have hδ : 0 < δ := adaptedOuterPlateauRadius_pos D
  have hRr : R < r := by
    dsimp [R, r, s]
    by_cases hA : 1 ≤ ‖D.A.symm.toContinuousLinearMap‖
    · rw [max_eq_left hA]
      exact D.adapted_chart_margin
    · have hA' : ‖D.A.symm.toContinuousLinearMap‖ ≤ 1 := le_of_not_ge hA
      rw [max_eq_right hA']
      have h0 : 2 * D.shell.dStar.1 < shellLocalRadius D.shell.toShellDispersionData 0 := by
        nlinarith [D.shell.dStar_small 0]
      have h1 : 2 * D.shell.dStar.1 < shellLocalRadius D.shell.toShellDispersionData 1 := by
        nlinarith [D.shell.dStar_small 1]
      convert lt_min h0 h1 using 1 <;> ring
  have hUopen : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hVopen : IsOpen V := by
    dsimp [V]
    exact Metric.isOpen_ball.union (isOpen_lt continuous_const continuous_norm)
  have hDsmooth : ContDiff ℝ ∞ (localDispersion D.shell flavor) := by
    change ContDiff ℝ ∞ (fun q => D.shell.D (D.shell.p flavor + q))
    exact D.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  have hdispNe : ∀ q ∈ U, localDispersion D.shell flavor q ≠ 0 := by
    intro q hq hzero
    have hqball : q ∈ Metric.ball (0 : ℝ × ℝ)
        (shellLocalRadius D.shell.toShellDispersionData flavor) := by
      have hr : r ≤ shellLocalRadius D.shell.toShellDispersionData flavor := by
        fin_cases flavor <;> simp [r]
      exact Metric.ball_subset_ball hr hq.1
    have hspec := shellLocalRadius_spec D.shell.toShellDispersionData flavor
    have hpos : 0 < shellLocalConstant D.shell.toShellDispersionData flavor * momentumNorm q :=
      mul_pos hspec.2.1 (momentumNorm_pos_of_ne_zero hq.2)
    have hle := hspec.2.2 q hqball |>.1
    change D.shell.D (D.shell.p flavor + q) = 0 at hzero
    rw [hzero] at hle
    simp at hle
    linarith
  have hnumSmooth : ContDiff ℝ ∞ (adaptedOuterCutoffNumerator D) := by
    unfold adaptedOuterCutoffNumerator
    let LA : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (s⁻¹) • D.A.toContinuousLinearMap
    let LI : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (s⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hAcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ => D.shell.chi (D.A (s⁻¹ • q))) := by
      have heq : (fun q : ℝ × ℝ => D.shell.chi (D.A (s⁻¹ • q))) =
          fun q => D.shell.chi (LA q) := by
        funext q
        simp [LA, map_smul]
      rw [heq]
      exact ContDiff.comp_continuousLinearMap (f := D.shell.chi) (g := LA)
        D.shell.chi_gevreyTwo.1
    have hIcomp : ContDiff ℝ ∞ (fun q : ℝ × ℝ => D.shell.chi (s⁻¹ • q)) := by
      have heq : (fun q : ℝ × ℝ => D.shell.chi (s⁻¹ • q)) =
          fun q => D.shell.chi (LI q) := by
        funext q
        rfl
      rw [heq]
      exact ContDiff.comp_continuousLinearMap (f := D.shell.chi) (g := LI)
        D.shell.chi_gevreyTwo.1
    exact hAcomp.sub hIcomp
  have hnumComplex : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => (adaptedOuterCutoffNumerator D q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hnumSmooth
  have hOnU : ContDiffOn ℝ ∞ (adaptedOuterCutoffDifference D flavor) U := by
    have hnumU : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ => (adaptedOuterCutoffNumerator D q : ℂ)) U :=
      hnumComplex.contDiffOn.mono (Set.subset_univ U)
    have hdenU : ContDiffOn ℝ ∞ (localDispersion D.shell flavor) U :=
      hDsmooth.contDiffOn.mono (Set.subset_univ U)
    have hinv : ContDiffOn ℝ ∞ (fun q => (localDispersion D.shell flavor q)⁻¹) U :=
      hdenU.inv (fun q hq => hdispNe q hq)
    have hprod := hnumU.mul hinv
    apply hprod.congr
    intro q hq
    simp [adaptedOuterCutoffDifference, div_eq_mul_inv]
  have hnumV : ∀ q ∈ V, adaptedOuterCutoffNumerator D q = 0 := by
    intro q hq
    rcases hq with hsmall | hlarge
    · exact adaptedOuterCutoffNumerator_eq_zero_of_small D
        (by simpa [Metric.mem_ball, dist_zero_right, δ] using hsmall)
    · exact adaptedOuterCutoffNumerator_eq_zero_of_large D
        (by simpa [R, Metric.mem_closedBall, dist_zero_right] using hlarge)
  have hOnV : ContDiffOn ℝ ∞ (adaptedOuterCutoffDifference D flavor) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    simp [adaptedOuterCutoffDifference, hnumV q hq]
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hsmall : q ∈ Metric.ball (0 : ℝ × ℝ) δ
      · exact Or.inr (Or.inl hsmall)
      · by_cases hlarge : R < ‖q‖
        · exact Or.inr (Or.inr hlarge)
        · left
          refine ⟨?_, ?_⟩
          · have hqR : ‖q‖ ≤ R := le_of_not_gt hlarge
            have hqnorm : ‖q‖ < r := lt_of_le_of_lt hqR hRr
            simpa [Metric.mem_ball, dist_zero_right] using hqnorm
          · intro hq0
            have hqδ : δ ≤ ‖q‖ := by
              have : ¬ ‖q‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hsmall
              exact le_of_not_gt this
            have hδnonneg : 0 ≤ δ := le_of_lt hδ
            have : ‖q‖ = 0 := by simpa [hq0] using (norm_zero : ‖(0 : ℝ × ℝ)‖ = 0)
            linarith
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

theorem adaptedOuterCutoffDifference_hasCompactSupport
    (D : AdaptedInfraredCutoffData) (flavor : Fin 2) :
    HasCompactSupport (adaptedOuterCutoffDifference D flavor) := by
  let R := 2 * D.shell.dStar.1 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro q hq
  change adaptedOuterCutoffDifference D flavor q ≠ 0 at hq
  have hnum : adaptedOuterCutoffNumerator D q ≠ 0 := by
    intro hz
    apply hq
    simp [adaptedOuterCutoffDifference, hz]
  by_contra hR
  have hnorm : ¬ ‖q‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR
  have hlarge : R < ‖q‖ := lt_of_not_ge hnorm
  exact hnum (adaptedOuterCutoffNumerator_eq_zero_of_large D (by simpa [R] using hlarge))

/-- A compactly supported smooth momentum symbol has a smooth continuous inverse-Fourier
interpolation. -/
private theorem shellInverseFourierInterpolation_contDiff_of_smooth_compact
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    ContDiff ℝ ∞ (shellInverseFourierInterpolation f) := by
  have hmom : ∀ n : ℕ, Integrable (fun q : ℝ × ℝ => ‖q‖ ^ n * ‖f q‖)
      (volume : Measure (ℝ × ℝ)) := by
    intro n
    have hc : Continuous (fun q : ℝ × ℝ => ‖q‖ ^ n * ‖f q‖) :=
      (continuous_norm.pow n).mul hf.continuous.norm
    exact hc.integrable_of_hasCompactSupport (hcompact.norm.mul_left)
  have hFT : ContDiff ℝ ∞
      (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f) :=
    VectorFourier.contDiff_fourierIntegral (L := momentumPairingCLM)
      (fun n _ => hmom n)
  have hscale : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))) := by
    fun_prop
  have heq : shellInverseFourierInterpolation f = fun x =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ f
          (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) := by
    funext x
    exact shellInverseFourierInterpolation_eq_scaledFourierIntegral f x
  rw [heq]
  exact (hFT.comp hscale).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

private theorem adaptedInfraredCutoff_isGevreyTwo (D : AdaptedInfraredCutoffData) (j : ℕ) :
    IsGevreyTwo (adaptedInfraredCutoff D j) := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s⁻¹ • D.A.toContinuousLinearMap
  have hfun : (fun q : ℝ × ℝ => D.shell.chi (L q)) = adaptedInfraredCutoff D j := by
    funext q
    simp [adaptedInfraredCutoff, L, s, smul_eq_mul]
  rw [← hfun]
  exact isGevreyTwo_comp_continuousLinearMap D.shell.chi D.shell.chi_gevreyTwo L

/-- The adapted cutoff is even. -/
theorem adaptedInfraredCutoff_even (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ∀ q, adaptedInfraredCutoff D j (-q) = adaptedInfraredCutoff D j q := by
  intro q
  simp [adaptedInfraredCutoff, map_neg, smul_neg, D.shell.chi_even]

/-- The adapted cutoff and shell profile retain Gevrey-2 regularity and evenness.
Moreover, the two flavor linearizations have the same radial profile, and composition of a
Gevrey-2 symbol with either fixed coordinate map retains its Gevrey-2 bounds. The outer-cutoff
correction is a smooth fixed-scale covariance. This proves the cutoff and outer-correction
clauses; the uniform position-space estimates and Gram bounds for the adapted shell covariance
are not asserted by this theorem. -/
theorem secInfraredCancellation_adaptedCutoffCovariance_profileAndOuter
    (D : AdaptedInfraredCutoffData) :
    (∀ j, IsGevreyTwo (adaptedInfraredCutoff D j)) ∧
    (∀ j q, adaptedInfraredCutoff D j (-q) = adaptedInfraredCutoff D j q) ∧
    (∀ q, ‖linearDispersion D.shell 1 q‖ = ‖linearDispersion D.shell 0 q‖) ∧
    (∀ j, IsGevreyTwo (adaptedInfraredShellCutoff D j)) ∧
    (∀ j q, adaptedInfraredShellCutoff D j (-q) = adaptedInfraredShellCutoff D j q) ∧
    (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f →
      IsGevreyTwo (fun x => f (D.A x))) ∧
    (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f →
      IsGevreyTwo (fun x => f (D.A.symm x))) ∧
    (∀ flavor, ContDiff ℝ ∞ (adaptedOuterCutoffCovariance D flavor)) := by
  refine ⟨adaptedInfraredCutoff_isGevreyTwo D, adaptedInfraredCutoff_even D,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [D.linear_minus_reflection]
    simp
  · intro j
    exact isGevreyTwo_sub (adaptedInfraredCutoff_isGevreyTwo D j)
      (adaptedInfraredCutoff_isGevreyTwo D (j + 1))
  · intro j q
    simp [adaptedInfraredShellCutoff, adaptedInfraredCutoff_even]
  · intro f hf
    exact isGevreyTwo_comp_continuousLinearMap f hf D.A.toContinuousLinearMap
  · intro f hf
    exact isGevreyTwo_comp_continuousLinearMap f hf D.A.symm.toContinuousLinearMap
  · intro flavor
    exact shellInverseFourierInterpolation_contDiff_of_smooth_compact
      (adaptedOuterCutoffDifference D flavor)
      (adaptedOuterCutoffDifference_contDiff D flavor)
      (adaptedOuterCutoffDifference_hasCompactSupport D flavor)

/-!
## Ingredient: adapted profiles and outer correction

Lean statement (verbatim):

```lean
theorem secInfraredCancellation_adaptedCutoffCovariance_profileAndOuter
    (D : AdaptedInfraredCutoffData) :
    (∀ j, IsGevreyTwo (adaptedInfraredCutoff D j)) ∧
    (∀ j q, adaptedInfraredCutoff D j (-q) = adaptedInfraredCutoff D j q) ∧
    (∀ q, ‖linearDispersion D.shell 1 q‖ = ‖linearDispersion D.shell 0 q‖) ∧
    (∀ j, IsGevreyTwo (adaptedInfraredShellCutoff D j)) ∧
    (∀ j q, adaptedInfraredShellCutoff D j (-q) = adaptedInfraredShellCutoff D j q) ∧
    (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f →
      IsGevreyTwo (fun x => f (D.A x))) ∧
    (∀ f : ℝ × ℝ → ℂ, IsGevreyTwo f →
      IsGevreyTwo (fun x => f (D.A.symm x))) ∧
    (∀ flavor, ContDiff ℝ ∞ (adaptedOuterCutoffCovariance D flavor))
```

- Real reflection `D(-k)=conj D(k)`: `AdaptedInfraredCutoffData.dispersion_reflection`.
- Opposite roots `p^-=-p^+`: `AdaptedInfraredCutoffData.opposite_zeros`.
- Linearized relation `L_-=-conj L_+`: `AdaptedInfraredCutoffData.linear_minus_reflection`.
- Invertible real coordinate map `A` and `|L_+(q)|=|Aq|`: the equivalence `A` and
  `linear_plus_coordinates`/`linear_plus_norm` fields.
- Scale `j` and both flavors: the shell cutoffs quantify over `j`; the third conjunct proves
  equality of the two linearized radial coordinates from `L_-=-conj L_+`.
- Adapted cutoff `χ(Aq/s_j)` and evenness: the first two conjuncts.
- Gevrey-2 regularity of the cutoff shell profile and coordinate transport of an arbitrary
  Gevrey-2 symbol: the fourth through seventh conjuncts and
  `isGevreyTwo_comp_continuousLinearMap`.
- Smooth fixed-scale outer-cutoff covariance: the final conjunct; the defining Fourier symbol has
  compact support, and the Fourier transform is smooth at every order.
- This is an ingredient to the complete node theorem in
  `InfraredAdaptedCutoffEstimates.lean`.
- Source: §5.4.1 [`sec:infrared-scales`]; graph node
  `sec:critical-flow#adapted-cutoff-covariance`.

-/

end TiltedIsing.Impl.RG

end
