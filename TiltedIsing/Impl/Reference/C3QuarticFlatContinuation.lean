-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPrinted
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceRealMarks
import TiltedIsing.Impl.Reference.C3WardShellContinuation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complex flat-history cancellation from the printed comparison

§5.7.1 [`sec:sharp-source-flow`]. Summing the aligned dyadic differences
gives a holomorphic flat-history limit. The real cancellation obtained
from the genuine printed trajectory forces this limit to vanish.
-/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem quarticFlat_norm_le_of_dyadic_and_realLimit
    (β : ℕ → ℂ → ℂ) {r B a : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (ha : 0 ≤ a) (ha' : a < 1)
    (hA : ∀ j, AnalyticOnNhd ℂ (β j) (ball 0 r))
    (hStep : ∀ j z, ‖z‖ < r → ‖β (j+1) z - β j z‖ ≤ B * ‖z‖^2 * a^j)
    (hReal : ∀ t : ℝ, 0 < t → t < r → Tendsto (fun j => β j t) atTop (𝓝 0)) :
    ∀ j z, ‖z‖ < r → ‖β j z‖ ≤ B / (1-a) * ‖z‖^2 * a^j := by
  intro j
  let D k z := β (k+j+1) z - β (k+j) z
  have hD (k : ℕ) : AnalyticOnNhd ℂ (D k) (ball 0 r) :=
    (hA (k+j+1)).sub (hA (k+j))
  have hb (x : ℂ) (hx : ‖x‖ < r) (k : ℕ) :
      ‖D k x‖ ≤ (B * ‖x‖^2 * a^j) * a^k := by
    simpa only [D, pow_add, mul_assoc, mul_comm (a^k) (a^j)] using hStep (k+j) x hx
  have hgeo := summable_geometric_of_lt_one ha ha'
  have hs (x : ℂ) (hx : ‖x‖ < r) : Summable (fun k => ‖D k x‖) :=
    (hgeo.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (hb x hx)
  have hM (k : ℕ) (x : ℂ) (hx : x ∈ ball 0 r) :
      ‖D k x‖ ≤ (B * r^2 * a^j) * a^k := by
    have hn := mem_ball_zero_iff.mp hx
    exact (hb x hn k).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) hn.le _) hB) (pow_nonneg ha _)) (pow_nonneg ha _))
  have hZero (t : ℝ) (ht : 0 < t) (htr : t < r) :
      β j t + ∑' k, D k t = 0 := by
    have hx : ‖(t : ℂ)‖ < r := by simpa [Complex.norm_real, abs_of_pos ht] using htr
    have h₁ := ((hs _ hx).of_norm.hasSum.tendsto_sum_nat).const_add (β j t)
    have h₂ := (hReal t ht htr).comp (tendsto_add_atTop_nat j)
    have htel (k : ℕ) : β j t + ∑ l ∈ Finset.range k, D l t = β (k+j) t := by
      let f (l : ℕ) := β (l+j) t
      have hD' (l : ℕ) : D l t = f (l+1) - f l := by
        simp only [D, f, Nat.add_right_comm l j 1]
      simp_rw [hD']
      rw [Finset.sum_range_sub]
      dsimp only [f, zero_add]
      abel
    exact tendsto_nhds_unique (h₁.congr htel) h₂
  have hident := (packet7C3_testedShellSum_eq_on_disc_of_realSlice hr (β j) (fun _ => 0) D
    (hA j) analyticOnNhd_const hD (hgeo.mul_left _) hM hZero).2
  intro z hz
  have hEq : β j z = -(∑' k, D k z) := eq_neg_of_add_eq_zero_left (hident (mem_ball_zero_iff.mpr hz))
  rw [hEq, norm_neg]
  calc
    _ ≤ ∑' k, ‖D k z‖ := norm_tsum_le_tsum_norm (hs z hz)
    _ ≤ ∑' k, (B * ‖z‖^2 * a^j) * a^k := (hs z hz).tsum_mono (hgeo.mul_left _) (hb z hz)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one ha ha']
      ring

/-- On the selected chart family, the genuine printed trajectory supplies
the real slice of the complex flat cancellation. The remaining
estimates here concern the signed complex prescribed beta and its
aligned dyadic differences. -/
theorem packet7C3Selected_complexFlatBeta_of_printedLocalization_and_dyadic
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hLocalization : GMT17Printed.ReferenceLocalizationComparison
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {r B a : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (ha : 0 ≤ a) (ha' : a < 1)
    (hDyadic : ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ i : W.weights × DressedSourceParameter s.val b,
        let G := packet7C3SelectedChart P i
        let β j (z : ℂ) := coefficientRgComplexReferencePrefixBeta G j (fun _ => z)
        (∀ j, AnalyticOnNhd ℂ (β j) (ball 0 r)) ∧
        (∀ j z, ‖z‖ < r → ‖β (j+1) z - β j z‖ ≤ B * ‖z‖^2 * a^j) ∧
        ∀ j (t : ℝ), |t| < r →
          β j t = (normalizedPureReferenceBeta G (fun _ => t) j : ℂ)) :
    ∃ S' r' : ℝ, 0 < S' ∧ S' ≤ S ∧ 0 < r' ∧ r' ≤ r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (z : ℂ), ‖z‖ < r' →
          ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => z)‖ ≤
            B / (1-a) * ‖z‖^2 * a^j := by
  obtain ⟨S', R, C, hS', hSS, hR, _, hFlat⟩ :=
    packet7C3Selected_flatBeta_of_printedLocalization support hsupport S hS hLocalization hPrinted
  refine ⟨S', min R r, hS', hSS, lt_min hR hr, min_le_right _ _, ?_⟩
  intro W s b P hs i
  obtain ⟨hAna, hStep, hReal⟩ := hDyadic W s b P (hs.trans hSS) i
  refine quarticFlat_norm_le_of_dyadic_and_realLimit _ (lt_min hR hr) hB ha ha'
    (fun j => (hAna j).mono (ball_subset_ball (min_le_right _ _)))
    (fun j z hz => hStep j z (hz.trans_le (min_le_right _ _))) ?_
  intro t ht htr
  have htr' : |t| < r := by rw [abs_of_pos ht]; exact htr.trans_le (min_le_right _ _)
  have htR : |t| ≤ R := by rw [abs_of_pos ht]; exact htr.le.trans (min_le_left _ _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ha₀ : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have ha₁ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha₀ ha₁).const_mul (C * |t|^2)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun j => ?_) hlim
  have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j = (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have he : coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => (t : ℂ)) =
      (normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t) j : ℂ) := hReal j t htr'
  rw [he, Complex.norm_real, Real.norm_eq_abs, hpow]
  exact hFlat W s b P hs i t htR j

end TiltedIsing.Impl.Reference
