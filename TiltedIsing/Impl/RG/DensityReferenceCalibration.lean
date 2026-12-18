-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeComplexDisc
public import TiltedIsing.Impl.RG.DensityTransferFromRatio

/-! # Calibration in the fixed C.3 reference history -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The initial raw coefficient is nonzero on the common real reference interval. -/
theorem packet8_referenceRawDensity_zero_ne_zero_of_halfRate
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {r ρ : ℝ}
    {multiplier : ι → ℤˣ → ℝ → ℝ}
    (h : Packet7C3NativeOneSourceHalfRate D r multiplier)
    (i : ι) (select : ℝ → ℝ) (hρ : 0 < ρ)
    (hfield : ∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field (D i) g j).re)
    {g : ℝ} (hg : |g| < r) (hgρ : |g| < ρ) (ω : Fin 2) :
    (packet7C3ReferenceDensityHistory (D i) select ρ hρ hfield).rawDensity g 0 ω ≠ 0 := by
  obtain ⟨_, _, _, hRead⟩ := h
  let w := packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)
  have hInitial := ((hRead i w).2 g hg).2.1
  intro hZero
  have hRaw : packet7C3RawDensity (D i) g 0 w = 0 := by
    simpa only [packet7C3ReferenceDensityHistory, ite_eq_left hgρ, w] using hZero
  exact hInitial (by simp [packet7C3OutgoingDensity, hRaw])

/-- The calibrated reference starts at one when the raw coefficient is nonzero. -/
theorem packet8_referenceDensity_zero_eq_one {D : AdaptedInfraredCutoffData}
    (R : Packet8ReferenceDensityHistory D) (g : ℝ) (ω : Fin 2)
    (h : R.rawDensity g 0 ω ≠ 0) : R.density g 0 ω = 1 := by
  have hField : ((R.field g 1).val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (R.field g 1).property.ne'
  unfold Packet8ReferenceDensityHistory.density
  exact div_self (div_ne_zero h hField)

/-- The half-rate and amplitude estimates control every denominator in the
physical-to-reference ratio when the cold scale is small. -/
theorem packet8_referenceDensity_norm_bounds_of_halfRate
    {q : ℕ → ℂ} {b : ℂ} {ε : ℝ}
    (hb : ‖b - 1‖ ≤ ε)
    (hq : ∀ j, ‖q j - b‖ ≤ ε * (2 : ℝ) ^ (-(j : ℝ) / 2))
    (hε : ε ≤ 1 / 4) (j : ℕ) : 1 / 2 ≤ ‖q j‖ ∧ ‖q j‖ ≤ 2 := by
  have hε₀ := (norm_nonneg _).trans hb
  have hPow : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
  have hDiff : ‖q j - b‖ ≤ ε := (hq j).trans (mul_le_of_le_one_right hε₀ hPow)
  have hOne : ‖q j - 1‖ ≤ 2 * ε := by
    calc
      ‖q j - 1‖ ≤ ‖q j - b‖ + ‖b - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ε := by linarith
  have hLower : ‖(1 : ℂ)‖ ≤ ‖q j‖ + ‖q j - 1‖ := by
    simpa [norm_sub_rev, add_comm] using norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (q j) 0
  have hUpper : ‖q j‖ ≤ ‖q j - 1‖ + ‖(1 : ℂ)‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (q j) 1 0
  simp only [norm_one] at hLower hUpper
  exact ⟨by linarith, by linarith⟩

/-- Convert the physical initial estimate into the initial ratio estimate by
using the same calibrated reference that appears in the recursion. -/
theorem packet8_initialDensityRatio_bound
    {D : AdaptedInfraredCutoffData} (R : Packet8ReferenceDensityHistory D)
    {g : ℝ} {ω : Fin 2} {u bare : ℂ} {ε : ℝ}
    (hq : R.rawDensity g 0 ω ≠ 0) (h : ‖u - bare‖ ≤ ε) :
    ‖u / R.density g 0 ω - bare‖ ≤ ε := by
  rwa [packet8_referenceDensity_zero_eq_one R g ω hq, div_one]

end TiltedIsing.Impl.RG
