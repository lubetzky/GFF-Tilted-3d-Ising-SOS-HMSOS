-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceLinearJets
import Mathlib.Tactic

/-! # Actual rescaled comparison symbol and its Taylor factors

This is the denominator-cancellation identity used in the proof of Lemma 5.18 [`lem:infrared-covariance`].
It is local on the nonvanishing-denominator open set, so all derivatives
can subsequently be taken there without inverse-at-zero artifacts.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The exact rescaled comparison formula at every point where the two
actual denominators are nonzero. -/
theorem rescaledShellMultiplierRemainder_eq_taylor_factors
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hd : normalizedRescaledLocalDispersion D j flavor q ≠ 0)
    (hl : linearDispersion D flavor q ≠ 0) :
    rescaledShellMultiplierRemainder D j flavor q =
      -(rescaledInfraredShellCutoff D j q : ℂ) *
        normalizedRescaledDispersionRemainder D j flavor q *
        (normalizedRescaledLocalDispersion D j flavor q)⁻¹ *
        (linearDispersion D flavor q)⁻¹ := by
  let s := infraredScale D j
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (by simp [s, infraredScale, D.dStar.property]))
  have hraw : localDispersion D flavor (s • q) ≠ 0 := by
    intro hz
    apply hd
    simp only [normalizedRescaledLocalDispersion]
    change localDispersion D flavor (s • q) / (s : ℂ) = 0
    rw [hz, zero_div]
  have hlin : linearDispersion D flavor (s • q) ≠ 0 := by
    change D.differential flavor (s • q) ≠ 0
    rw [map_smul, RCLike.real_smul_eq_coe_mul]
    exact mul_ne_zero hs hl
  simp only [rescaledShellMultiplierRemainder, shellMultiplier, linearShellMultiplier,
    normalizedRescaledDispersionRemainder, normalizedRescaledLocalDispersion,
    rescaledInfraredShellCutoff]
  change (if _ : localDispersion D flavor (s • q) ≠ 0 then _ else _) -
    (if _ : linearDispersion D flavor (s • q) ≠ 0 then _ else _) = _
  rw [dif_pos hraw, dif_pos hlin]
  have hscale : linearDispersion D flavor (s • q) = (s : ℂ) * linearDispersion D flavor q := by
    exact (D.differential flavor).map_smul s q
  change (infraredShellCutoff D j (s • q) : ℂ) / localDispersion D flavor (s • q) -
    (infraredShellCutoff D j (s • q) : ℂ) / linearDispersion D flavor (s • q) =
    -(infraredShellCutoff D j (s • q) : ℂ) *
      ((localDispersion D flavor (s • q) - linearDispersion D flavor (s • q)) / (s : ℂ) ^ 2) *
      (localDispersion D flavor (s • q) / (s : ℂ))⁻¹ * (linearDispersion D flavor q)⁻¹
  rw [hscale]
  field_simp [hraw, hl, hs]
  <;> ring

/-- The pointwise factorization is valid on a whole neighborhood, and
therefore identifies the actual coordinate derivatives of all orders. -/
theorem rescaledShellMultiplierRemainder_partial_eq_taylor_factors
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hd : normalizedRescaledLocalDispersion D j flavor q ≠ 0)
    (hl : linearDispersion D flavor q ≠ 0) (a b : ℕ) :
    shellMultiPartial (rescaledShellMultiplierRemainder D j flavor) (a, b) q =
      shellMultiPartial (fun y => -(rescaledInfraredShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D j flavor y *
        (normalizedRescaledLocalDispersion D j flavor y)⁻¹ *
        (linearDispersion D flavor y)⁻¹) (a, b) q := by
  have hdc := (normalizedRescaledLocalDispersion_contDiff D j flavor).continuous
  have hlc : Continuous (linearDispersion D flavor) := (D.differential flavor).continuous
  have he : rescaledShellMultiplierRemainder D j flavor =ᶠ[nhds q]
      (fun y => -(rescaledInfraredShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D j flavor y *
        (normalizedRescaledLocalDispersion D j flavor y)⁻¹ *
        (linearDispersion D flavor y)⁻¹) := by
    filter_upwards [hdc.continuousAt.eventually_ne hd, hlc.continuousAt.eventually_ne hl]
      with y hdy hly
    exact rescaledShellMultiplierRemainder_eq_taylor_factors D j flavor y hdy hly
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  exact (infraredDirectionalJet_congr (1, 0) a
    (infraredDirectionalJet_congr (0, 1) b he)).eq_of_nhds

end TiltedIsing.Impl.RG
