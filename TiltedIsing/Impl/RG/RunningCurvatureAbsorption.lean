-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureData
import Mathlib.Tactic

/-! # The cutoff multiplier produced by a scalar quadratic jet

The final sentence of Lemma 5.20 [`lem:running-curvature`] and its Gaussian cutoff convention
in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An inverse-covariance shift by `z L` changes `f/L`
to `f/(L+z f L)`, hence gives the common multiplier `1+z f`.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Scalar quadratic-jet absorption with the source cutoff retained. -/
@[expose] noncomputable def runningScalarAbsorptionMultiplier
    (cut : ℝ × ℝ → ℂ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  1 + z * cut q

/-- The cutoff factor in the quadratic-jet absorption formula is derived
by algebraic inversion, not removed from the new denominator. -/
theorem runningScalarAbsorption_covariance (f L z : ℂ) :
    f / (L + z * f * L) = (f / L) / (1 + z * f) := by
  rw [show L + z * f * L = L * (1 + z * f) by ring, div_mul_eq_div_div]

/-- Small scalar quadratic jets have uniform nonvanishing and rescaled
Gevrey bounds. The constants are independent of the jet coefficient.
The hypotheses concern the actual cutoff, not the resulting multiplier.
-/
theorem runningScalarAbsorption_uniform_bounds
    (cut : ℝ × ℝ → ℂ) (hc : ContDiff ℝ ∞ cut)
    (hnorm : ∀ q, ‖cut q‖ ≤ 1) (K R : ℝ) (hK : 0 < K) (hR : 0 < R)
    (hj : ∀ q a b, ‖shellMultiPartial cut (a, b) q‖ ≤
      K * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → RunningCurvatureMultiplierBounds (1 / 2) (2 + K) R
      (runningScalarAbsorptionMultiplier cut z) := by
  intro z hz
  have hzc : ContDiff ℝ ∞ (fun q => z * cut q) := contDiff_const.mul hc
  refine ⟨contDiff_const.add hzc, ?_⟩
  intro q hq
  have hpert : ‖z * cut q‖ ≤ 1 / 2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hnorm q) (norm_nonneg z)).trans (by simpa using hz)
  refine ⟨?_, ?_⟩
  · have hh := norm_add_le (1 + z * cut q) (-(z * cut q))
    simp only [add_neg_cancel_right, norm_one, norm_neg] at hh
    change 1 / 2 ≤ ‖1 + z * cut q‖
    linarith
  · intro a b
    change ‖shellMultiPartial (fun y => (1 : ℂ) + z * cut y) (a, b) q‖ ≤ _
    rw [runningMultiPartial_add contDiff_const hzc, runningMultiPartial_const_mul hc]
    by_cases hab : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
        Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · rw [shellMultiPartial_const a b 1 (by omega), zero_add, norm_mul]
      have hz₁ : ‖z‖ ≤ 1 := hz.trans (by norm_num)
      calc
        _ ≤ ‖shellMultiPartial cut (a, b) q‖ := mul_le_of_le_one_left (norm_nonneg _) hz₁
        _ ≤ K * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := hj q a b
        _ ≤ _ := by gcongr; linarith

/-- Both the cumulative cutoff and every shell cutoff from the source setup give admissible common multipliers after a small scalar jet.
The derivative bounds follow from the actual cutoff's Gevrey bounds.
-/
theorem runningScalarAbsorption_source_cutoff_bounds (D : InfraredShellData) :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      RunningCurvatureMultiplierBounds (1 / 2) K R
        (runningScalarAbsorptionMultiplier (fun q => (D.chi q : ℂ)) z) ∧
      ∀ j, RunningCurvatureMultiplierBounds (1 / 2) K R
        (runningScalarAbsorptionMultiplier (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) z) := by
  obtain ⟨hc, Ac, Rc, hAc, hRc, hjc⟩ := isGevreyTwo_ofReal D.chi_gevreyTwo
  obtain ⟨hs, As, Rs, hAs, hRs, hjs⟩ := isGevreyTwo_ofReal
    (rescaledInfraredShellCutoff_isGevreyTwo D 0)
  let K := Ac + As
  let R := Rc + Rs
  have hK : 0 < K := add_pos hAc hAs
  have hR : 0 < R := add_pos hRc hRs
  refine ⟨2 + K, R, by positivity, hR, ?_⟩
  intro z hz
  constructor
  · apply runningScalarAbsorption_uniform_bounds _ hc _ K R hK hR _ z hz
    · intro q
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (infraredCutoff_value_bounds D q).1]
      exact (infraredCutoff_value_bounds D q).2
    · intro q a b
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hc.contDiffOn q
        (Set.mem_univ q) a b).trans ((hjc (a + b) q).trans (by dsimp [K, R]; gcongr <;> linarith))
  · intro j
    have heq : (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) =
        (fun q => (rescaledInfraredShellCutoff D 0 q : ℂ)) := by
      rw [rescaledInfraredShellCutoff_eq_zeroScale]
    have hsmooth : ContDiff ℝ ∞ (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) := by
      rw [heq]; exact hs
    apply runningScalarAbsorption_uniform_bounds _ hsmooth _ K R hK hR _ z hz
    · intro q
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact infraredShellCutoff_abs_le_one D j _
    · intro q a b
      rw [heq]
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hs.contDiffOn q
        (Set.mem_univ q) a b).trans ((hjs (a + b) q).trans (by dsimp [K, R]; gcongr <;> linarith))

end TiltedIsing.Impl.RG
