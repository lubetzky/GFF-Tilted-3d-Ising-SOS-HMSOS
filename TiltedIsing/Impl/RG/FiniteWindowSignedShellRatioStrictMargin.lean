-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedAllDepthComparison
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativePrefixMargin
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # The strict native margin in the form the all-prefix ratio ball consumes

The all-prefix theorem `packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes` takes
`∀ l ≤ j, ‖nativeStepRatio D g l‖ < 1/201` at the selected chart and real coupling `g`. This file
proves that hypothesis on one coupling disc, uniformly in the depth `j`, in two forms:

* from the carry comparison of the selected member (`selectedNativeRatio_strict_of_carry`,
 the proof of the `selectedFiniteWindow_nativeRatio_strict_of_quarticIncrementRate`, with the
 carry bound as hypothesis), which on a member below the cap of
 `selectedNativeAllDepthComparison_of_proposition10` needs only the GMT17 input;
* from `Packet7R0QuarticIncrementRate` itself, by the cited theorem. -/

public section

open Metric Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- A linear carry bound on one complex disc gives a strict `1/201` ratio margin at every depth,
on one smaller disc chosen before the chart and the depth. The proof is that of the 
`selectedFiniteWindow_nativeRatio_strict_of_quarticIncrementRate`
(`SelectedFiniteWindowNativePrefixMargin.lean`) with the carry bound as hypothesis. -/
theorem selectedNativeRatio_strict_of_carry
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    (hCarry : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (g : ℂ), ‖g‖ < δ →
      ‖nativeCarry (packet7C3SelectedChart P i) j g - 1‖ ≤ A * ‖g‖) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ < 1 / 201 := by
  obtain ⟨d₀, C, hd₀, hC, hUV⟩ := selectedNativeUV_kinetic_le P
  let d := min (min δ d₀) (min (1 / (402 * A)) (1 / (201 * C)))
  refine ⟨d, lt_min (lt_min hδ hd₀) (lt_min (by positivity) (by positivity)), ?_⟩
  intro i g hg j
  have hIn := hg.trans_le (min_le_left (min δ d₀) _)
  have hSmall := hg.trans_le (min_le_right (min δ d₀) _)
  cases j with
  | zero =>
    refine (hUV i g (hIn.trans_le (min_le_right δ d₀))).1.trans_lt ?_
    have h := (lt_div_iff₀ (by positivity : 0 < 201 * C)).mp
      (hSmall.trans_le (min_le_right (1 / (402 * A)) _))
    linarith only [h]
  | succ j =>
    let z := nativeStepRatio (packet7C3SelectedChart P i) g (j + 1)
    let c := (1 + z)⁻¹
    have hc : ‖c - 1‖ < 1 / 402 := by
      change ‖nativeCarry (packet7C3SelectedChart P i) j g - 1‖ < 1 / 402
      refine (hCarry i j g (hIn.trans_le (min_le_left δ d₀))).trans_lt ?_
      have h := (lt_div_iff₀ (by positivity : 0 < 402 * A)).mp
        (hSmall.trans_le (min_le_left _ (1 / (201 * C))))
      linarith only [h]
    have hcNorm : 1 / 2 ≤ ‖c‖ := by
      have hn : ‖(1 : ℂ)‖ ≤ ‖c‖ + ‖c - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖c - (c - 1)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_one] at hn
      linarith
    have hne : 1 + z ≠ 0 := by
      intro h
      have : c = 0 := by simp [c, h]
      rw [this, norm_zero] at hcNorm
      norm_num at hcNorm
    have hDiv : ‖1 + z‖ ≤ 2 := by
      have hInv : c⁻¹ = 1 + z := inv_inv _
      rw [← hInv, norm_inv]
      exact (inv_anti₀ (by norm_num : 0 < (1 : ℝ) / 2) hcNorm).trans (by norm_num)
    have hz : z = (1 + z) * (1 - c) := by
      change z = (1 + z) * (1 - (1 + z)⁻¹)
      rw [mul_sub, mul_one, mul_inv_cancel₀ hne]
      ring
    change ‖z‖ < 1 / 201
    calc
      ‖z‖ = ‖1 + z‖ * ‖c - 1‖ := by
        conv_lhs => rw [hz, norm_mul, norm_sub_rev]
      _ ≤ 2 * ‖c - 1‖ := mul_le_mul_of_nonneg_right hDiv (norm_nonneg _)
      _ < 1 / 201 := by linarith

/-- **The strict margin from the GMT17 input.** On a member below the cap of
`selectedNativeAllDepthComparison_of_proposition10`, the native ratios of the selected charts are
`< 1/201` at every depth for complex couplings `‖g‖ < d`, with `d` chosen before the chart. -/
theorem selectedNativeRatio_strict_of_comparisonCap
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ < 1 / 201 := by
  obtain ⟨δ, A, hδ, hA, hComp⟩ :=
    (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose_spec.2 P hs
  exact selectedNativeRatio_strict_of_carry P hδ hA fun i j g hg =>
    ((hComp i).2.2 j g (mem_ball_zero_iff.mpr hg)).1

/-- **The hypothesis `hzStrict` of the all-prefix ratio ball, from the GMT17 input.** The form is that of
`packet9SignedShellUniformRatioBall_of_cutoffSeed_allPrefixes`: real couplings `|g| < d`, every
depth `j`, every `l ≤ j` (indexed by `Fin (j + 1)`), the same chart family. -/
theorem selectedNativeRatio_strict_prefix_of_comparisonCap
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ j : ℕ, ∀ l : Fin (j + 1),
        ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ < 1 / 201 := by
  obtain ⟨d, hd, h⟩ := selectedNativeRatio_strict_of_comparisonCap support hsupport hPrinted P hs
  refine ⟨d, hd, fun i g hg j l => h i (g : ℂ) ?_ l⟩
  rwa [Complex.norm_real, Real.norm_eq_abs]

/-- **The hypothesis `hzStrict` of the all-prefix ratio ball, from the quartic increment rate.**
The cap `S` depends on the support only. -/
theorem selectedNativeRatio_strict_prefix_of_quarticIncrementRate
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > (0 : ℝ), ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      Packet7R0QuarticIncrementRate (packet7C3SelectedChart P) →
      ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ j : ℕ, ∀ l : Fin (j + 1),
          ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) l‖ < 1 / 201 := by
  obtain ⟨S, hS, H⟩ := selectedFiniteWindow_nativeRatio_strict_of_quarticIncrementRate support hsupport
  refine ⟨S, hS, fun {W b s} P hs hRate => ?_⟩
  obtain ⟨d, hd, h⟩ := H P hs hRate
  refine ⟨d, hd, fun i g hg j l => h i (g : ℂ) ?_ l⟩
  rwa [Complex.norm_real, Real.norm_eq_abs]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
