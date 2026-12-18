-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
public import TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Uniform strict native margin for the finite-window divisor tail -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- The native carry estimate gives a strict ratio margin at every depth
on one smaller disc, chosen before the selected chart and depth. -/
theorem selectedFiniteWindow_nativeRatio_strict_of_quarticIncrementRate
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      Packet7R0QuarticIncrementRate D →
      ∃ d > 0, ∀ i (g : ℂ), ‖g‖ < d → ∀ j, ‖nativeStepRatio (D i) g j‖ < 1/201 := by
  obtain ⟨S,hS,H⟩ := selectedNativeAllDepthComparison_of_quarticIncrementRate support hsupport
  refine ⟨S,hS,?_⟩
  intro W b s P hs D hRate
  obtain ⟨δ,A,hδ,hA,hCarry⟩ := H P hs hRate
  obtain ⟨d₀,C,hd₀,hC,hUV⟩ := selectedNativeUV_kinetic_le P
  let d := min (min δ d₀) (min (1/(402*A)) (1/(201*C)))
  refine ⟨d, lt_min (lt_min hδ hd₀) (lt_min (by positivity) (by positivity)), ?_⟩
  intro i g hg j
  have hIn := hg.trans_le (min_le_left (min δ d₀) _)
  have hSmall := hg.trans_le (min_le_right (min δ d₀) _)
  cases j with
  | zero =>
    refine (hUV i g (hIn.trans_le (min_le_right δ d₀))).1.trans_lt ?_
    have h := (lt_div_iff₀ (by positivity : 0 < 201*C)).mp
      (hSmall.trans_le (min_le_right (1/(402*A)) _))
    linarith only [h]
  | succ j =>
    have hδg : g ∈ Metric.ball (0 : ℂ) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hIn.trans_le (min_le_left δ d₀)
    let z := nativeStepRatio (D i) g (j+1)
    let c := (1+z)⁻¹
    have hc : ‖c - 1‖ < 1/402 := by
      change ‖nativeCarry (D i) j g - 1‖ < 1/402
      refine ((hCarry i).2.2 j g hδg).1.trans_lt ?_
      have h := (lt_div_iff₀ (by positivity : 0 < 402*A)).mp (hSmall.trans_le (min_le_left _ (1/(201*C))))
      linarith only [h]
    have hcNorm : 1/2 ≤ ‖c‖ := by
      have hn : ‖(1 : ℂ)‖ ≤ ‖c‖ + ‖c - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖c - (c - 1)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      rw [norm_one] at hn
      linarith
    have hne : 1+z ≠ 0 := by
      intro h
      have : c = 0 := by simp [c,h]
      rw [this,norm_zero] at hcNorm
      norm_num at hcNorm
    have hDiv : ‖1+z‖ ≤ 2 := by
      have hInv : c⁻¹ = 1+z := inv_inv _
      rw [← hInv,norm_inv]
      exact (inv_anti₀ (by norm_num : 0 < (1:ℝ)/2) hcNorm).trans (by norm_num)
    have hz : z = (1+z) * (1-c) := by
      change z = (1+z) * (1-(1+z)⁻¹)
      rw [mul_sub,mul_one,mul_inv_cancel₀ hne]
      ring
    change ‖z‖ < 1/201
    calc
      ‖z‖ = ‖1+z‖ * ‖c-1‖ := by
        conv_lhs => rw [hz,norm_mul,norm_sub_rev]
      _ ≤ 2 * ‖c-1‖ := mul_le_mul_of_nonneg_right hDiv (norm_nonneg _)
      _ < 1/201 := by linarith

/-- The direct cutoff-first comparison to each native ratio gives
the common divisor tail of a finite prefix. This form also accepts the
scale-zero comparison stated with arbitrary tolerance. -/
theorem zAt_eventually_prefix_divisor_le_of_nativeComparison
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hNative : ∀ k : Fin (j+1), ‖nativeStepRatio D (g : ℂ) k‖ < 1/201)
    (hNear : ∀ (k : Fin (j+1)) (ε : ℝ), 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        ‖zAt ⟨D,L,hL,N⟩ g k - nativeStepRatio D (g : ℂ) k‖ < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      ∀ k : Fin (j+1), ‖zAt ⟨D,L,hL,N⟩ g k‖ ≤ 1/201 ∧
        ‖(1 + zAt ⟨D,L,hL,N⟩ g k)⁻¹‖ ≤ 201/200 := by
  let ε (k : Fin (j+1)) := 1/201 - ‖nativeStepRatio D (g : ℂ) k‖
  have hAll := (eventually_all (ι := Fin (j+1))).2
    fun k => hNear k (ε k) (sub_pos.mpr (hNative k))
  filter_upwards [hAll] with L hL
  intro hp
  apply (eventually_all (ι := Fin (j+1))).2
  intro k
  filter_upwards [hL k hp] with N hN
  let z := zAt ⟨D,L,hp,N⟩ g k
  let v := nativeStepRatio D (g : ℂ) k
  have h : ‖z‖ ≤ ‖z-v‖ + ‖v‖ := by simpa only [sub_add_cancel] using norm_add_le (z-v) v
  change ‖z-v‖ < 1/201 - ‖v‖ at hN
  have hz : ‖z‖ ≤ 1/201 := by linarith only [h,hN]
  exact ⟨hz, norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hz)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
