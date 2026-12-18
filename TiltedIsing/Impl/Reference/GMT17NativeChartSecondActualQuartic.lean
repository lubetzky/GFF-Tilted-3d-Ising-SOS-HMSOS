-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondPrefixBudget
public import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # The all-order outgoing quartic of the prepared checkerboard prefix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem secondChart_reserve_of_gram {b c : ℝ}
    (hgram : 4 * (Real.sqrt c / b) ≤ 0.09) :
    (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt c / b) ≤ 1 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  have h : (Real.sqrt 2)⁻¹ ≤ 4 / 5 := by
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

/-- The all-order chart quartic estimate at the actual two-shell
prefix. The primitive chart control at the product top is the sole
shell hypothesis. The first inner shell uses the folded multiplier
and the trim uses the checkerboard sampler. Constants are chosen
before the coupling and the trial second entry. -/
theorem chartCalibratedSecond_actual_quartic_le_of_topShellControl_at_small_rate
    (D : InfraredShellData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ (v : JetFlowLocalVector) (c₁₀ cΓ₀ : ℝ),
      JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
        (fun _ : Fin 1 => (v, 0))) (Real.sqrt 2 * κ) (infraredScale D 0) c₁₀ cΓ₀ →
      ∃ r J : ℝ, 0 < r ∧ 0 ≤ J ∧ ∀ (a : ℝ) (h : Hist 1) (η : ℝ),
        0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
        ‖KernelChart.z h‖ ≤ 1 / 2 →
        (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
        (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
        ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η →
        let C := chartTwoStartUnitCandidate D
        let B := C.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
        let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
        ‖L / 2 - (h (Fin.last 1)).1.2.2 / 2‖ ≤ J * η ^ 2 := by
  obtain ⟨c₁, cΓ, κ₀, hc₁, hcΓ, hκ₀, HShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨κ₁, hκ₁, HTrim⟩ := chartCellSineRem_first_normAt_le D
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun κ hκ hκcap v c₁₀ cΓ₀ P => ?_⟩
  let m := max cΓ₀ (2 * cΓ)
  obtain ⟨b, hb, hgram, _⟩ := jetFlow_choose_degree 1 m
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hres₀ : (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ₀ / (2 * b)) ≤ 1 := by
    apply secondChart_reserve_of_gram
    refine le_trans ?_ hgram
    have hh := Real.sqrt_le_sqrt (le_max_left cΓ₀ (2 * cΓ))
    have hdiv : Real.sqrt cΓ₀ / (2 * b) ≤ Real.sqrt m / b :=
      ((div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hb₀ (by linarith : b ≤ 2 * b))).trans
        (div_le_div_of_nonneg_right hh hb₀.le)
    linarith
  have hres : (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    apply secondChart_reserve_of_gram
    have hh := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_max_right cΓ₀ (2 * cΓ))) hb₀.le
    linarith
  obtain ⟨R, X, Y, hR, hX, hY, H⟩ :=
    chartCalibratedSecond_prepared_budgets_of_topShellControl D v hκ hb P hres₀
      (HTrim κ hκ (hκcap.trans (min_le_right _ _)) (2 * b) (by linarith))
  let lineRatio := (2 * c₁) / (2 * cΓ)
  have hLineRatio : 0 ≤ lineRatio := by dsimp only [lineRatio]; positivity
  let J := 12 / b ^ 4 * (4 * jetKernelOneStepSelfConstant *
    (Real.sqrt (2 * cΓ) / b) ^ 2 * Y + 2 * lineRatio * X ^ 2)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  let r := min R (1 + lineRatio * X)⁻¹
  refine ⟨r, J, lt_min hR (by positivity), by dsimp only [J]; positivity, ?_⟩
  intro a h η hη hηr ha hz hν hv hu C B L
  obtain ⟨hP, hHigh⟩ := H a h η hη (hηr.trans (min_le_left _ _)) ha hz hν hv hu
  have hs₀ : lineRatio * (X * η) ≤ 1 := by
    have hs : η ≤ (1 + lineRatio * X)⁻¹ := hηr.trans (min_le_right _ _)
    rw [← one_div, le_div_iff₀ (by positivity)] at hs
    nlinarith only [hs, hη]
  obtain ⟨S⟩ := HShell hκ.le (hκcap.trans (min_le_left _ _)) (j := 1) le_rfl h hz
  let ζ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := by
    intro he
    have hzeta : ζ + -KernelChart.z h = (1 : ℂ) := add_neg_cancel_right _ _
    have hh := norm_add_le ζ (-KernelChart.z h)
    rw [hzeta, he, norm_zero, norm_neg, norm_one, zero_add] at hh
    linarith
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖1 + KernelChart.z h‖ ≤ 2
    linarith
  have hShell : JetKernelTreeShellControl (C.pair h) κ (infraredScale D 1) (2 * c₁) (2 * cΓ) := by
    have T := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
    change JetKernelTreeShellControl (rescalePairing (C.oldUnitPair h) ζ)
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D 1) (2 * c₁) (2 * cΓ) at T
    rw [C.rescale_oldUnitPair h hζ] at T
    exact T.lowerRate hκ.le
      (le_mul_of_one_le_right hκ.le (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))))
  exact chartCalibratedSecond_quartic_le_of_prepared_mass D h B hκ hb₀ hX hY hη
    hShell hres hP hHigh hs₀

/-- The all-order chart quartic estimate at the actual two-shell
prefix. The primitive chart control at the product top is the sole
shell hypothesis. The first inner shell uses the folded multiplier
and the trim uses the checkerboard sampler. Constants are chosen
before the coupling and the trial second entry. -/
theorem chartCalibratedSecond_actual_quartic_le_of_topShellControl (D : InfraredShellData) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (v : JetFlowLocalVector) (c₁₀ cΓ₀ : ℝ),
      JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
        (fun _ : Fin 1 => (v, 0))) (Real.sqrt 2 * κ) (infraredScale D 0) c₁₀ cΓ₀ →
      ∃ r J : ℝ, 0 < r ∧ 0 ≤ J ∧ ∀ (a : ℝ) (h : Hist 1) (η : ℝ),
        0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
        ‖KernelChart.z h‖ ≤ 1 / 2 →
        (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
        (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
        ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η →
        let C := chartTwoStartUnitCandidate D
        let B := C.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
        let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
        ‖L / 2 - (h (Fin.last 1)).1.2.2 / 2‖ ≤ J * η ^ 2 := by
  obtain ⟨κ, hκ, H⟩ := chartCalibratedSecond_actual_quartic_le_of_topShellControl_at_small_rate D
  exact ⟨κ, hκ, H κ hκ le_rfl⟩

end TiltedIsing.Impl.Reference.GMT17Native
