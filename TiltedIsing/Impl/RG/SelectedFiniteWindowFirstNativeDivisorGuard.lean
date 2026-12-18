-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstNativeRatioLimit
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry

/-! # The actual first divisor on the selected physical tail -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The first outgoing divisor satisfies the sharp trim guard on one
selected period and cutoff tail, with the radius fixed before the chart. -/
theorem selectedFiniteWindow_zAt_one_eventually_divisorGuard
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        ‖zAt w g 1‖ ≤ 1/201 ∧ ‖(1+zAt w g 1)⁻¹‖ ≤ 201/200 := by
  obtain ⟨da,hda,Ha⟩ := selectedFiniteWindow_zAt_one_physicalLimits_eq_native P
  obtain ⟨dn,C,hdn,hC,Hn⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  let d := min da (min dn (1/(201*C)))
  refine ⟨d,lt_min hda (lt_min hdn (by positivity)),?_⟩
  intro i g hg D
  have hg' : ‖(g : ℂ)‖ < d := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hg
  obtain ⟨_,_,hNative⟩ := Hn i g (hg'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz : ‖nativeStepRatio D (g : ℂ) 1‖ < 1/201 := by
    refine hNative.trans_lt ?_
    have hh := (lt_div_iff₀ (by positivity : 0 < 201*C)).mp
      (hg'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hh]
  obtain ⟨Z,hCut,hPeriod⟩ := Ha i g (hg.trans_le (min_le_left _ _))
  let S := {L : ℝ // max 1 (packet7InitialRadius D/2)⁻¹ ≤ L}
  have hAll := hCut.and (hPeriod.norm.eventually (gt_mem_nhds hz))
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hAll
  filter_upwards [eventually_ge_atTop L₀.val] with L hL
  intro hPos
  let x : S := ⟨L,L₀.property.trans hL⟩
  have h := hL₀ x hL
  filter_upwards [h.1.norm.eventually (gt_mem_nhds h.2)] with N hN
  have hNorm : ‖zAt ⟨D,L,hPos,N⟩ g 1‖ ≤ 1/201 := hN.le
  exact ⟨hNorm, norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hNorm)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
