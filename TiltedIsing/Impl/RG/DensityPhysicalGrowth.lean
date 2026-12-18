-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth

/-! # Uniform physical source growth for the density comparison -/

public section

namespace TiltedIsing.Impl.RG

open Finset

/-- The block constants fix the cold threshold before the member is chosen.
The same blocks give the coarse memory bound, the initial forcing price and
the four-channel bilinear growth bound. -/
theorem packet8_densityPhysicalGrowth_of_flowInputs
    {K C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 < θ) (hRate : θ < (2 : ℝ) ^ (-(3 / 4 : ℝ))) :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
      {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
      (a : CoefficientRgFiniteSource F) {κ ρ : ℝ}
      {S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace}
      {state free : ℕ → SourceRGRawSourceSpace},
      CoefficientRgPhysicalSourceFlowInputsAt D O δ₀ a κ ρ K C θ S state free →
      O.dBeta ≤ δ →
      (∀ j t, t ≤ j → ‖S.memory j t‖ ≤ B * O.dBeta * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j-t)) ∧
      (∀ j, ‖S.forcing (state 0) j‖ ≤ B * O.dBeta * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j) ∧
      (∀ j, ∑ b : Fin 2 × Fin 2, ‖coefficientRgPhysicalSourceReadout D O δ₀ a j b.1 b.2‖ ≤
        4 * C * ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ j) := by
  let R := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hR : 0 < R := hθ.trans hRate
  have hR₁ : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let Bm := max C (C ^ 2 / θ)
  let Bf := C * (C + C / (R - θ)) + C
  let B := Bm + Bf + 2 * |K|
  have hBm : 1 ≤ Bm := hC.trans (le_max_left ..)
  have hBf : 0 ≤ Bf := by dsimp [Bf]; positivity [zero_le_one.trans hC, sub_pos.mpr hRate]
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg K]
  let A := 2 * B + B / (1 - R)
  have hA : 0 < A := by dsimp [A]; positivity [sub_pos.mpr hR₁]
  let q := (2 : ℝ) ^ (1 / 16 : ℝ)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  refine ⟨B, hB, (q - 1) / A, div_pos (sub_pos.mpr hq) hA, ?_⟩
  intro D κFlow ρFlow O F δ₀ a κ ρ S state free h hCold
  obtain ⟨hd, hd₁, hsmall⟩ := h.decay_small
  have hMem j t (ht : t ≤ j) : ‖S.memory j t‖ ≤ B * O.dBeta * R ^ (j-t) := by
    refine (S.memory_le_of_small_injection (zero_le_one.trans hC) hd hθ h.local_interaction
      h.remainder_readout h.remainder_injection h.remainder_step j t ht).trans ?_
    have hle : Bm ≤ B := by dsimp [B]; linarith [abs_nonneg K]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hle hd)
      (pow_le_pow_left₀ hθ.le hRate.le _) (by positivity) (by positivity)
  have hForcing j : ‖S.forcing (state 0) j‖ ≤ B * O.dBeta * R ^ j := by
    refine (S.forcing_le_of_free_trajectory (zero_le_one.trans hC) hd hθ.le hRate
      h.remainder_readout h.remainder_step (state 0) free h.initial_defect h.free_defect
      h.free_readout j).trans ?_
    have hle : Bf ≤ B := by dsimp [B]; linarith [abs_nonneg K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hd) (by positivity)
  have hNorm j : ‖S.ζ j‖ ≤ 1 + B * O.dBeta ^ 2 := by
    rw [h.scalar j]
    refine (O.sourceNormalization_inv_norm_le_of_causal h.causal h.normalization hsmall j).trans ?_
    have hle : 2 * K ≤ B := by dsimp [B]; linarith [le_abs_self K]
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg O.dBeta)]
  refine ⟨hMem, hForcing, fun j => ?_⟩
  let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
  have hGrowth := sourceFlowCoefficient_growth_of_affineRecursion Γ S.ζ S.memory
    (S.forcing (state 0)) (S.affineRecursion h.step) B O.dBeta R hB.le hd hd₁ hR.le hR₁
    hNorm hMem (fun t => (hForcing t).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hR.le hR₁.le))) j
  have hq' : 1 + A * O.dBeta ≤ q := by
    have := (le_div_iff₀ hA).mp hCold
    linarith only [this]
  have hΓ : ‖Γ j‖ ≤ C * q ^ j :=
    hGrowth.trans (mul_le_mul (max_le hC h.initial_readout)
      (pow_le_pow_left₀ (by positivity) hq' _) (by positivity) (zero_le_one.trans hC))
  calc
    _ ≤ ∑ _b : Fin 2 × Fin 2, ‖Γ j‖ :=
      sum_le_sum fun b _ => (norm_le_pi_norm (Γ j b.1) b.2).trans (norm_le_pi_norm (Γ j) b.1)
    _ ≤ ∑ _b : Fin 2 × Fin 2, C * q ^ j := sum_le_sum fun _ _ => hΓ
    _ = _ := by simp [q, mul_assoc]

end TiltedIsing.Impl.RG
