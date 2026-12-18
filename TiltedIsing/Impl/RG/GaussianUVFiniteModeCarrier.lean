-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVAdaptedSignedPeriodization
public import TiltedIsing.Impl.RG.GaussianUVSpatialShellGramRevised
public import TiltedIsing.Impl.Reference.GMT20UVBandComparison
import Mathlib.Tactic

/-! # The finite antiperiodic carrier for the UV shell -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open scoped FourierTransform

/-- The scaled real-offset shell is supported on the finite mode carrier. Its grid sum is
therefore the corresponding finite-carrier sum. -/
theorem packet8GaussianPartialShellMultiplier_P180_finite_mode_carrier
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (j : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (chirality : Bool)
    (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    let S := irModes (gmt20NativeUVRadius N) L
    (∀ z, z ∉ S → packet8GaussianPartialShellMultiplier D j θ chirality
      ((adaptedMode L z).1 / packet8UVLengthUnit D,
        (adaptedMode L z).2 / packet8UVLengthUnit D) = 0) ∧
    (∀ z ∈ S, momentumNorm
      ((adaptedMode L z).1 / packet8UVLengthUnit D,
        (adaptedMode L z).2 / packet8UVLengthUnit D) ≤ 4 * Real.rpow 2 (j : ℝ)) ∧
    ∀ x, (∑' z : ℤ × ℤ, packet8GaussianPartialShellMultiplier D j θ chirality
      ((adaptedMode L z).1 / packet8UVLengthUnit D,
        (adaptedMode L z).2 / packet8UVLengthUnit D) *
      Complex.exp (Complex.I * (momentumPairing
        ((adaptedMode L z).1 / packet8UVLengthUnit D,
          (adaptedMode L z).2 / packet8UVLengthUnit D) x : ℂ))) =
      ∑ z ∈ S, packet8GaussianPartialShellMultiplier D j θ chirality
        ((adaptedMode L z).1 / packet8UVLengthUnit D,
          (adaptedMode L z).2 / packet8UVLengthUnit D) *
        Complex.exp (Complex.I * (momentumPairing
          ((adaptedMode L z).1 / packet8UVLengthUnit D,
            (adaptedMode L z).2 / packet8UVLengthUnit D) x : ℂ)) := by
  dsimp only
  let σ := packet8UVLengthUnit D
  have hσ : 0 < σ := by
    dsimp [σ, packet8UVLengthUnit]
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hσlog : Real.rpow 2 (Real.logb 2 σ) = σ :=
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hσ
  have hscaleσ : (j : ℝ) + θ = (N : ℝ) - Real.logb 2 σ := by
    simpa [σ] using hscale
  have hscalePow : Real.rpow 2 ((j : ℝ) + θ) = (2 : ℝ) ^ N / σ := by
    rw [hscaleσ]
    calc
      Real.rpow 2 ((N : ℝ) - Real.logb 2 σ) =
          Real.rpow 2 (N : ℝ) / Real.rpow 2 (Real.logb 2 σ) :=
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _
      _ = (2 : ℝ) ^ N / σ := by
        have hN : Real.rpow 2 (N : ℝ) = (2 : ℝ) ^ N := Real.rpow_intCast 2 N
        rw [hN, hσlog]
  have hrad : gmt20NativeUVRadius N = 2 * (2 : ℝ) ^ N := by
    unfold gmt20NativeUVRadius
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hradScaled : gmt20NativeUVRadius N / σ =
      2 * Real.rpow 2 ((j : ℝ) + θ) := by
    rw [hrad]
    calc
      (2 * (2 : ℝ) ^ N) / σ = 2 * ((2 : ℝ) ^ N / σ) := by ring
      _ = 2 * Real.rpow 2 ((j : ℝ) + θ) := by rw [← hscalePow]
  have hradBound : gmt20NativeUVRadius N / σ ≤ 4 * Real.rpow 2 (j : ℝ) := by
    have hθpow : Real.rpow 2 ((j : ℝ) + θ) ≤
        Real.rpow 2 ((j : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le
        (by norm_num : 1 ≤ (2 : ℝ)) (by linarith)
    have hθpow' : Real.rpow 2 ((j : ℝ) + θ) ≤
        2 * Real.rpow 2 (j : ℝ) := by
      calc
        Real.rpow 2 ((j : ℝ) + θ) ≤ Real.rpow 2 ((j : ℝ) + 1) := hθpow
        _ = Real.rpow 2 (j : ℝ) * Real.rpow 2 1 :=
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
        _ = 2 * Real.rpow 2 (j : ℝ) := by simp [mul_comm]
    rw [hradScaled]
    nlinarith
  have hnativeLower (z : ℤ × ℤ)
      (hz : z ∉ irModes (gmt20NativeUVRadius N) L) :
      gmt20NativeUVRadius N ≤ momentumNorm (adaptedMode L z) := by
    have h := GMT20Parameters.le_planeNorm_of_not_mem_irModes
      (by unfold gmt20NativeUVRadius; positivity) hL hz
    simpa [momentumNorm, GMT20Parameters.planeNorm] using h
  have hscaledNorm (z : ℤ × ℤ) :
      momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) =
        σ⁻¹ * momentumNorm (adaptedMode L z) := by
    simpa [div_eq_mul_inv, mul_comm] using
      momentumNorm_scale (adaptedMode L z) σ⁻¹ (inv_pos.mpr hσ)
  have hscaledLower (z : ℤ × ℤ)
      (hz : z ∉ irModes (gmt20NativeUVRadius N) L) :
      gmt20NativeUVRadius N / σ ≤
        momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) := by
    rw [hscaledNorm]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (hnativeLower z hz)
      (inv_nonneg.mpr hσ.le)
  have hfirstCoeff : Real.rpow 2 (-(j : ℝ) - θ) *
      (gmt20NativeUVRadius N / σ) = 2 := by
    have hneg : Real.rpow 2 (-(j : ℝ) - θ) =
        (Real.rpow 2 ((j : ℝ) + θ))⁻¹ := by
      calc
        Real.rpow 2 (-(j : ℝ) - θ) = Real.rpow 2 (-((j : ℝ) + θ)) := by
          congr 1 <;> ring
        _ = (Real.rpow 2 ((j : ℝ) + θ))⁻¹ :=
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
    rw [hneg, hradScaled]
    have hEpos : 0 < Real.rpow 2 ((j : ℝ) + θ) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    calc
      (Real.rpow 2 ((j : ℝ) + θ))⁻¹ *
          (2 * Real.rpow 2 ((j : ℝ) + θ)) =
          2 * ((Real.rpow 2 ((j : ℝ) + θ))⁻¹ *
            Real.rpow 2 ((j : ℝ) + θ)) := by ring
      _ = 2 := by rw [inv_mul_cancel₀ hEpos.ne']; ring
  have hsecondCoeff : Real.rpow 2 (-(j : ℝ)) *
      (gmt20NativeUVRadius N / σ) = 2 * Real.rpow 2 θ := by
    rw [hradScaled]
    have hneg : Real.rpow 2 (-(j : ℝ)) = (Real.rpow 2 (j : ℝ))⁻¹ :=
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
    have hadd : Real.rpow 2 ((j : ℝ) + θ) =
        Real.rpow 2 (j : ℝ) * Real.rpow 2 θ :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    rw [hneg]
    have hpow : Real.rpow 2 (j : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    calc
      (Real.rpow 2 (j : ℝ))⁻¹ *
          (2 * Real.rpow 2 ((j : ℝ) + θ)) =
          2 * ((Real.rpow 2 (j : ℝ))⁻¹ * Real.rpow 2 (j : ℝ)) *
            Real.rpow 2 θ := by rw [hadd]; ring
      _ = 2 * Real.rpow 2 θ := by rw [inv_mul_cancel₀ hpow]; ring
  have hθlower : 1 ≤ Real.rpow 2 θ := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : 1 ≤ (2 : ℝ)) hθ₀
    simpa using h
  have houtside : ∀ z, z ∉ irModes (gmt20NativeUVRadius N) L →
      packet8GaussianPartialShellMultiplier D j θ chirality
        ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) = 0 := by
    intro z hz
    have hqLower := hscaledLower z hz
    have harg₁ : 2 ≤ Real.rpow 2 (-(j : ℝ) - θ) *
        momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) := by
      calc
        2 = Real.rpow 2 (-(j : ℝ) - θ) *
            (gmt20NativeUVRadius N / σ) := hfirstCoeff.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hqLower
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    have harg₂ : 2 ≤ Real.rpow 2 (-(j : ℝ)) *
        momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) := by
      calc
        2 ≤ 2 * Real.rpow 2 θ := by nlinarith [hθlower]
        _ = Real.rpow 2 (-(j : ℝ)) *
            (gmt20NativeUVRadius N / σ) := hsecondCoeff.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hqLower
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    let P := packet7C3Parameters D
    have hcut : packet8GaussianPartialShellCutoff D j θ
        ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) = 0 := by
      change P.chi (Real.rpow 2 (-(j : ℝ) - θ) *
          momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)) -
        P.chi (Real.rpow 2 (-(j : ℝ)) *
          momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ)) = 0
      rw [P.chi.eq_zero _ harg₁, P.chi.eq_zero _ harg₂]
      ring
    simp [packet8GaussianPartialShellMultiplier, hcut]
  have hinside (z : ℤ × ℤ) (hz : z ∈ irModes (gmt20NativeUVRadius N) L) :
      momentumNorm ((adaptedMode L z).1 / σ, (adaptedMode L z).2 / σ) ≤
        4 * Real.rpow 2 (j : ℝ) := by
    have hzNorm : momentumNorm (adaptedMode L z) < gmt20NativeUVRadius N := by
      exact (Finset.mem_filter.mp hz).2
    rw [hscaledNorm]
    calc
      σ⁻¹ * momentumNorm (adaptedMode L z) ≤
          σ⁻¹ * gmt20NativeUVRadius N :=
        mul_le_mul_of_nonneg_left hzNorm.le (inv_nonneg.mpr hσ.le)
      _ = gmt20NativeUVRadius N / σ := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ 4 * Real.rpow 2 (j : ℝ) := hradBound
  refine ⟨houtside, hinside, ?_⟩
  intro x
  rw [tsum_eq_sum (s := irModes (gmt20NativeUVRadius N) L) (by
    intro z hz
    rw [houtside z hz]
    simp)]

end TiltedIsing.Impl.RG.Weak51

end
