-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityMixedCutoffBound
import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import Mathlib.Tactic

/-! # The uniform bubble estimate for the full radial cutoff -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The infrared endpoint in the mixed-shell estimate already vanishes on
all antiperiodic modes of the full torus. -/
theorem referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero
    (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) :
    referenceDensityScaleCutoff L (referenceDensityTorusIRScaleIndex L - 1) k = 0 := by
  let h := referenceDensityTorusIRScaleIndex L - 1
  have hlo : (h + 1 : ℤ) ≤ Int.floor (Real.logb 2 (L⁻¹)) := by
    dsimp [h, referenceDensityTorusIRScaleIndex]
    omega
  have hpow : (2 : ℝ) ^ (h + 1) ≤ L⁻¹ := by
    rw [← Real.rpow_intCast]
    apply (Real.le_logb_iff_rpow_le (by norm_num) (inv_pos.mpr hL)).mp
    exact (show ((h + 1 : ℤ) : ℝ) ≤ ⌊Real.logb 2 (L⁻¹)⌋ from by exact_mod_cast hlo).trans
      (Int.floor_le _)
  change honeycombShellCutoff ((2 : ℝ)^(-h) • referenceDensityShellMomentum L k) = 0
  apply honeycombShellCutoff_zero
  have hnorm : momentumNorm ((2 : ℝ)^(-h) • referenceDensityShellMomentum L k) =
      (2 : ℝ)^(-h) * momentumNorm (referenceDensityShellMomentum L k) :=
    momentumNorm_scale _ _ (by positivity)
  rw [hnorm]
  have h := hpow.trans (by
    simpa only [one_div] using referenceDensityShellMomentum_norm_lower L hL k)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at h
  rw [zpow_neg, inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr h

/-- Rewriting the full cutoff as the mixed band with its vanishing lower
endpoint yields the same bound for all transfers, including transfer zero. -/
theorem referenceDensityTorusBubble_uniformBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ N ω p,
      ‖referenceDensityTorusBubble L hL N ω p‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := referenceDensityMixedCutoffBubble_uniformBound
  refine ⟨C, hC, ?_⟩
  intro L hL hL1 N ω p
  by_cases hp : p = 0
  · rw [hp, show (0 : ℤ × ℤ) = (0,0) from rfl, referenceDensityTorusBubble_zero, norm_zero]
    exact hC.le
  let M := referenceDensityTorusIRScaleIndex L - 1
  have hlog : Real.logb 2 (L⁻¹) ≤ 0 :=
    (Real.logb_le_iff_le_rpow (by norm_num) (inv_pos.mpr hL)).mpr
      (by simpa using inv_le_one_of_one_le₀ hL1)
  have hM' : M ≤ 0 := by
    have hf : Int.floor (Real.logb 2 (L⁻¹)) ≤ 0 := by
      have hh := (Int.floor_le (Real.logb 2 (L⁻¹))).trans hlog
      exact_mod_cast hh
    dsimp [M, referenceDensityTorusIRScaleIndex]
    omega
  have hM : M ≤ (N : ℤ) := hM'.trans (Int.natCast_nonneg N)
  have hprop (k : ℤ × ℤ) : referenceDensityMixedCutoffPropagator L M N ω k =
      referenceDensityRawPropagatorMultiplier L hL N ω k := by
    unfold referenceDensityMixedCutoffPropagator
    let n := ((N : ℤ) - M).toNat
    have hN : M + (n : ℤ) = (N : ℤ) := by dsimp [n]; omega
    rw [show (∑ h ∈ Finset.Icc (M + 1) (N : ℤ), referenceDensityShellPropagator L h ω k) =
        ∑ i ∈ Finset.range n, referenceDensityShellPropagator L (M + 1 + (i : ℤ)) ω k by
      refine Finset.sum_bij' (fun h _ => (h - (M + 1)).toNat)
        (fun i _ => M + 1 + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        simp only [Finset.mem_range]
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Icc]
        omega
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        omega
      · intro i hi
        omega
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        congr 1
        omega]
    rw [← referenceDensityTorusBandMultiplier_eq_sum, hN]
    have hzero : referenceDensityScaleCutoff L M k = 0 :=
      referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL k
    simp only [referenceDensityScalePropagator, hzero, Complex.ofReal_zero, zero_div, sub_zero]
    simp only [referenceDensityScaleCutoff, referenceDensityRawPropagatorMultiplier,
      referenceDensityCutoffMultiplier, referenceDensityPhysicalCutoffScale, referenceDensityUVScale,
      referenceDensityShellMomentum_eq_physicalModeMomentum, referenceDensityShellDispersion,
      referenceDensityTorusMomentum_eq_physicalModeMomentum, zpow_neg, zpow_natCast]
  have hEq : referenceDensityMixedCutoffBubble L hL N M M ω p =
      referenceDensityTorusBubble L hL N ω p := by
    simp only [referenceDensityMixedCutoffBubble, referenceDensityTorusBubble, hprop]
  rw [← hEq]
  exact hbound L hL1 N M M le_rfl hM le_rfl hM ω p hp

end TiltedIsing.Impl.RG
