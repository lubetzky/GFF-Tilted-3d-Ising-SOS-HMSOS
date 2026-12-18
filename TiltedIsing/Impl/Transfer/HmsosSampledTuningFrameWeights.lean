-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledScaledEndpoint
import Mathlib.Tactic

/-! # Common spatial and degree weights for tuning and the receiving frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The tuned member's spatial weight can be below the tuning calculus cap
and retain the outer-to-half-chart reserve over the stopped calculus.
Both dimensionless weights precede the outer cutoff (§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosI103SampledTuningWeights_of_scaledRows
    {row exterior pressure κCap : ℝ} (hrow : 0 < row) (hext : 0 < exterior)
    (hPressure : 0 < pressure) (hκCap : 0 < κCap) :
    ∃ (κ κStop : {u : ℝ // 0 < u}), κ.val ≤ κCap ∧
      (∀ k : ℝ, k ≤ κStop.val → Real.sqrt 2 * k ≤ κ.val) ∧
    ∀ (s : {u : ℝ // 0 < u}), s.val ≤ 1 →
      ∃ (a : {u : ℝ // 0 < u}) (η : ℝ), 0 < η ∧
        2 * a.val ≤ min row exterior * Real.sqrt s.val ∧
        2 * a.val ≤ 1 ∧ 12 * a.val ≤ pressure / 4 ∧
        2 * κ.val * Real.sqrt s.val + η ≤ a.val := by
  obtain ⟨_, k, _, _, hWeights⟩ := hmsosI103SampledEndpointWeights_of_scaledRows hrow hext hPressure
  let κ : {u : ℝ // 0 < u} := ⟨min k.val κCap, lt_min k.property hκCap⟩
  refine ⟨κ, ⟨κ.val / 2, half_pos κ.property⟩, min_le_right _ _, ?_, ?_⟩
  · intro x hx
    have hroot : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    calc
      _ ≤ Real.sqrt 2 * (κ.val / 2) := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
      _ ≤ 2 * (κ.val / 2) := mul_le_mul_of_nonneg_right hroot (half_pos κ.property).le
      _ = κ.val := by ring
  · intro s hs
    obtain ⟨a, η, _, hη, hEdge, hOne, hP, hMargin⟩ := hWeights s hs
    refine ⟨a, η, hη, hEdge, hOne, hP, ?_⟩
    have h := mul_le_mul_of_nonneg_right (show κ.val ≤ k.val from min_le_left _ _) (Real.sqrt_nonneg s.val)
    linarith

/-- A positive upper bound for the outer scale pays all degree reserves
at once. The reciprocal degree parameter can feed the tuning and residual
calculi and leaves the strict engineering reserve of the stopped flow
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledCommonDegree_of_calculi
    (Cstop Ctune : JetFlowConstants) (εres : ConditionalRGDegreeParameter)
    {frameDegree c : ℝ} (hFrame : 1 < frameDegree) (hc : 0 < c) :
    ∃ (R : {u : ℝ // 1 < u}) (ε : ConditionalRGDegreeParameter) (cap : ℝ),
      ε.val = R.val⁻¹ ∧ 0 < cap ∧ frameDegree ≤ R.val ∧
      Cstop.ρ ≤ R.val ∧ Ctune.ρ ≤ R.val ∧ ε.val ≤ εres.val ∧
      Cstop.ρ * (Real.sqrt 2 * ε.val) < 1 ∧
      ∀ s : ℝ, s ≤ cap → 4 * R.val * Real.sqrt s ≤ c := by
  let R₀ := max frameDegree (max (2 * Cstop.ρ) (max Ctune.ρ εres.val⁻¹))
  have hR₁ : 1 < R₀ := hFrame.trans_le (le_max_left _ _)
  have hR : 0 < R₀ := zero_lt_one.trans hR₁
  let R : {u : ℝ // 1 < u} := ⟨R₀, hR₁⟩
  let ε : ConditionalRGDegreeParameter := ⟨R₀⁻¹, inv_pos.mpr hR, inv_lt_one_of_one_lt₀ hR₁⟩
  let cap := (c / (4 * R₀)) ^ 2
  have hstop : 2 * Cstop.ρ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hres : εres.val⁻¹ ≤ R₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R, ε, cap, rfl, by dsimp [cap]; positivity, le_max_left _ _, ?_,
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_, ?_, ?_⟩
  · linarith [Cstop.rho_ge_one]
  · change R₀⁻¹ ≤ εres.val
    rw [← inv_inv εres.val]
    exact inv_anti₀ (inv_pos.mpr εres.property.1) hres
  · change Cstop.ρ * (Real.sqrt 2 * R₀⁻¹) < 1
    rw [← mul_assoc, ← div_eq_mul_inv, div_lt_one hR]
    have hroot : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    exact (mul_lt_mul_of_pos_left hroot (zero_lt_one.trans_le Cstop.rho_ge_one)).trans_le (by
      simpa only [mul_comm] using hstop)
  · intro s hs
    change 4 * R₀ * Real.sqrt s ≤ c
    have hcoef : 0 < 4 * R₀ := by positivity
    have h := Real.sqrt_le_sqrt hs
    rw [show cap = (c / (4 * R₀)) ^ 2 from rfl, Real.sqrt_sq (div_nonneg hc.le hcoef.le)] at h
    exact (mul_le_mul_of_nonneg_left h hcoef.le).trans_eq (mul_div_cancel₀ c hcoef.ne')

end TiltedIsing.Impl.Transfer
