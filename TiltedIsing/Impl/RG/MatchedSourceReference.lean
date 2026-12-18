-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedSourceReferenceCandidate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Normalizing the matched reference source flow

§5.7.1 [`sec:sharp-source-flow`]. These are the algebra and
small-error estimates for dividing the two running asymptotics.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- A summable quartic increment estimate gives the corresponding
reference history rate at the matched limit, as used at §5.7.1 [`sec:sharp-source-flow`].
The same tail estimate applies to the difference of logarithmic
normalization increments at §5.7.1 [`sec:sharp-source-flow`]. -/
theorem matchedReferenceHistoryTail_of_incrementBound
    (H : ℕ → ℝ) (limit : ℝ) (hlim : Tendsto H atTop (𝓝 limit))
    {A q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hH : ∀ j, ‖H (j + 1) - H j‖ ≤ A * q ^ j)
    (j : ℕ) :
    ‖limit - H j‖ ≤ A * q ^ j * (1 - q)⁻¹ := by
  let D (n : ℕ) := H (n + 1) - H n
  have hMajor := (summable_geometric_of_lt_one hq₀ hq₁).mul_left A
  have hNorm : Summable (fun n => ‖D n‖) :=
    hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) hH
  have hD : Summable D := hNorm.of_norm
  have hT : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, D i) atTop (𝓝 (limit - H 0)) := by
    simp only [D, Finset.sum_range_sub]
    exact hlim.sub tendsto_const_nhds
  have hTotal : (∑' n, D n) = limit - H 0 :=
    tendsto_nhds_unique (hD.hasSum.tendsto_sum_nat) hT
  have hTail : (∑' n, D (n + j)) = limit - H j := by
    have h := hD.sum_add_tsum_nat_add j
    rw [hTotal] at h
    simp only [D, Finset.sum_range_sub] at h
    change (∑' n, (H (n + j + 1) - H (n + j))) = _
    linarith
  have hShift (n : ℕ) : ‖D (n + j)‖ ≤ (A * q ^ j) * q ^ n := by
    simpa only [pow_add, mul_comm (q ^ n) (q ^ j), ← mul_assoc] using hH (n + j)
  have hShiftMajor := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (A * q ^ j)
  have hShiftNorm := hShiftMajor.of_nonneg_of_le (fun _ => norm_nonneg _) hShift
  rw [← hTail]
  refine (norm_tsum_le_tsum_norm hShiftNorm).trans ?_
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁] using
    hShiftNorm.tsum_le_tsum hShift hShiftMajor

/-- Division of the unnormalized source and field asymptotics
subtracts their scaling exponents. The error retains its decay. -/
theorem matchedReferenceNormalizedSource_of_asymptotics
    {Y Z B A eY eZ : ℂ} {ηY ηZ : ℝ} (j : ℕ)
    (hY : Y = B * ((2 : ℝ) ^ (ηY * j) : ℝ) * (1 + eY))
    (hZ : Z = A * ((2 : ℝ) ^ (ηZ * j) : ℝ) * (1 + eZ))
    (hA : A ≠ 0) (heZ : ‖eZ‖ ≤ 1 / 2) :
    ∃ e : ℂ, ‖e‖ ≤ 2 * (‖eY‖ + ‖eZ‖) ∧
      Y / Z = B / A * ((2 : ℝ) ^ ((ηY - ηZ) * j) : ℝ) * (1 + e) := by
  have hden : 1 / 2 ≤ ‖1 + eZ‖ := by
    have h := norm_sub_le (1 + eZ) eZ
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hne : 1 + eZ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden
    norm_num at hden
  refine ⟨(eY - eZ) / (1 + eZ), ?_, ?_⟩
  · rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖1 + eZ‖)).mpr
    calc
      ‖eY - eZ‖ ≤ ‖eY‖ + ‖eZ‖ := norm_sub_le _ _
      _ ≤ 2 * (‖eY‖ + ‖eZ‖) * ‖1 + eZ‖ := by
        nlinarith [mul_nonneg (add_nonneg (norm_nonneg eY) (norm_nonneg eZ))
          (sub_nonneg.mpr hden)]
  · rw [hY, hZ, sub_mul, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Complex.ofReal_div]
    have hpow : (((2 : ℝ) ^ (ηZ * j) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
    field_simp [hA, hne, hpow]
    ring

/-- Uniformly small relative errors give nonvanishing and control
ratios between arbitrary scales, as in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem matchedReferenceSource_ratio_of_normalizedAsymptotics
    (q : ℕ → ℂ) {B : ℂ} {ξ : ℝ} (e : ℕ → ℂ)
    (hB : B ≠ 0) (he : ∀ j, ‖e j‖ ≤ 1 / 2)
    (hq : ∀ j, q j = B * ((2 : ℝ) ^ (ξ * j) : ℝ) * (1 + e j)) :
    (∀ j, q j ≠ 0) ∧
      ∀ j k : ℕ, ‖q k / q j‖ ≤ 3 * (2 : ℝ) ^ (|ξ| * |(k : ℝ) - j|) := by
  have hLower (j : ℕ) : 1 / 2 ≤ ‖1 + e j‖ := by
    have h := norm_sub_le (1 + e j) (e j)
    rw [add_sub_cancel_right, norm_one] at h
    linarith [he j]
  have hUpper (j : ℕ) : ‖1 + e j‖ ≤ 3 / 2 := by
    have h := norm_add_le (1 : ℂ) (e j)
    rw [norm_one] at h
    linarith [he j]
  have hPos (j : ℕ) : 0 < (2 : ℝ) ^ (ξ * j) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hRel (j : ℕ) : 0 < ‖1 + e j‖ := by linarith [hLower j]
  have hNorm (j : ℕ) : ‖q j‖ = ‖B‖ * (2 : ℝ) ^ (ξ * j) * ‖1 + e j‖ := by
    rw [hq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hPos j).le]
  have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB
  refine ⟨fun j => norm_pos_iff.mp ?_, fun j k => ?_⟩
  · rw [hNorm]
    exact mul_pos (mul_pos hBn (hPos j)) (hRel j)
  rw [norm_div, hNorm j, hNorm k]
  have hPow : (2 : ℝ) ^ (ξ * (k : ℝ)) / (2 : ℝ) ^ (ξ * (j : ℝ)) ≤
      (2 : ℝ) ^ (|ξ| * |(k : ℝ) - (j : ℝ)|) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [← mul_sub, ← abs_mul]
    exact le_abs_self _
  have hError : ‖1 + e k‖ / ‖1 + e j‖ ≤ 3 := by
    apply (div_le_iff₀ (hRel j)).2
    linarith [hUpper k, hLower j]
  calc
    _ = ((2 : ℝ) ^ (ξ * (k : ℝ)) / (2 : ℝ) ^ (ξ * (j : ℝ))) *
          (‖1 + e k‖ / ‖1 + e j‖) := by
      field_simp [hBn.ne', (hPos j).ne', (hRel j).ne']
    _ ≤ (2 : ℝ) ^ (|ξ| * |(k : ℝ) - (j : ℝ)|) * 3 :=
      mul_le_mul hPow hError (by positivity) (by positivity)
    _ = _ := mul_comm _ _

/-- A local inverse of the analytic infrared coupling is available
with the linear size estimate and local uniqueness in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem matchedReferenceCoupling_of_quarticLimit
    (Q : GMT20QuarticReadout) (hf : GMT20ReferenceQuarticLimitCandidate Q) :
    let f := Q.infrared
    ∃ g : ℝ → ℝ,
      (∀ᶠ target in 𝓝 (0 : ℝ), f (g target) = target ∧ |g target| ≤ 2 * |target|) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), g (f x) = x) := by
  intro f
  obtain ⟨hAnalytic, ε, C, hε, _, hReadout⟩ := hf
  have hApprox x hx := (hReadout x hx).1
  have hZero : f 0 = 0 := by
    have h := hApprox 0 (by simpa)
    simpa using h
  have hApprox' : (fun x : ℝ => f x - x) =O[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
    refine IsBigO.of_bound C ?_
    have hNear : ∀ᶠ x : ℝ in 𝓝 0, ‖x‖ < ε :=
      continuous_norm.continuousAt.tendsto.eventually (eventually_lt_nhds (by simpa))
    filter_upwards [hNear] with x hx
    simpa only [Real.norm_eq_abs, abs_pow] using hApprox x hx
  have hDeriv : HasDerivAt f 1 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa [hZero] using hApprox'.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2))
  have hStrict : HasStrictDerivAt f 1 0 := by
    have hA : AnalyticAt ℝ f 0 := hAnalytic
    simpa only [hDeriv.deriv] using hA.hasStrictDerivAt
  have hone : (1 : ℝ) ≠ 0 := one_ne_zero
  let g := hStrict.localInverse f 1 0 hone
  have hRight : ∀ᶠ target : ℝ in 𝓝 0, f (g target) = target := by
    simpa only [hZero] using hStrict.eventually_right_inverse hone
  have hg : HasStrictDerivAt g 1 0 := by
    simpa only [hZero, inv_one] using hStrict.to_localInverse hone
  have hg0 : g 0 = 0 := by
    simpa [hZero] using (hStrict.eventually_left_inverse hone).self_of_nhds
  have hSmall := (hasDerivAt_iff_isLittleO_nhds_zero.mp hg.hasDerivAt).bound (by norm_num : (0 : ℝ) < 1)
  refine ⟨g, ?_, hStrict.eventually_left_inverse hone⟩
  filter_upwards [hRight, hSmall] with target htarget hb
  have hB : |g target - target| ≤ |target| := by simpa [hg0, Real.norm_eq_abs] using hb
  constructor
  · exact htarget
  · have h := abs_add_le (g target - target) target
    rw [sub_add_cancel] at h
    linarith

end TiltedIsing.Impl.RG
