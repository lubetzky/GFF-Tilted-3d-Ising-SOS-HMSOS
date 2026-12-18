-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstNativeRatioLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerSeed
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionStepRatioRun

/-! # A linear bound on the first outgoing ratio of the actual window -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The lifted ordinary recursion at zero coupling is identically zero
at every physical or auxiliary period. -/
theorem finiteWindow_ordinary_zero_coupling (w : Window) (j : ℕ) :
    ordinary w 0 j = fun _ => 0 := by
  induction j with
  | zero => exact funext (seed_free w)
  | succ j ih =>
    funext S
    simp only [ordinary, ih, scalarRatio_zero_potential, step, integrate, nativeShellInput_free,
      map_zero, expTrunc_zero, partialWick_one, logNormalized_one]

/-- The first outgoing ratio costs at most a chart-uniform constant times the
bare coupling. The same disc also gives the sharp inverse-divisor bound. -/
theorem selectedFiniteWindow_zAt_one_eventually_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ‖zAt w g 1‖ ≤ C*|g| ∧ ‖(1+zAt w g 1)⁻¹‖ ≤ 201/200 := by
  obtain ⟨da,hda,Ha⟩ := selectedFiniteWindow_zAt_one_physicalLimits_eq_native P
  obtain ⟨dn,C,hdn,hC,Hn⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  let K := C+1
  let d := min da (min dn (1/(201*K)))
  have hK : 0 < K := add_pos hC one_pos
  refine ⟨K,d,hK,lt_min hda (lt_min hdn (by positivity)),?_⟩
  intro i g hg
  have hBound : K*|g| ≤ 1/201 := by
    have hDisc := (lt_div_iff₀ (by positivity : 0 < 201*K)).mp
      (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [show |g| * (201*K) = 201*(K*|g|) by ring, hDisc]
  suffices hLinear : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ‖zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ g 1‖ ≤ K*|g| by
    exact hLinear.mono fun L hL h => (hL h).mono fun M hm =>
      ⟨hm,norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small (hm.trans hBound))⟩
  rcases eq_or_ne g 0 with rfl | hg₀
  · refine Filter.Eventually.of_forall fun L hL => Filter.Eventually.of_forall fun M => ?_
    simp only [zAt, localAt, finiteWindow_ordinary_zero_coupling, scalarRatio_zero_potential,
      norm_zero, abs_zero, mul_zero, le_refl]
  let D := packet7C3SelectedChart P i
  have hgN : ‖(g : ℂ)‖ < dn := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_,_,hNative⟩ := Hn i (g : ℂ) hgN
  have hz : ‖nativeStepRatio D (g : ℂ) 1‖ < K*|g| := by
    rw [Complex.norm_real,Real.norm_eq_abs] at hNative
    exact hNative.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right C one_pos) (abs_pos.mpr hg₀))
  obtain ⟨Z,hCut,hPeriod⟩ := Ha i g (hg.trans_le (min_le_left _ _))
  let Side := {L : ℝ // max 1 (packet7InitialRadius D/2)⁻¹ ≤ L}
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (hCut.and (hPeriod.norm.eventually (gt_mem_nhds hz)))
  filter_upwards [eventually_ge_atTop L₀.val] with L hL
  intro hPos
  let x : Side := ⟨L,L₀.property.trans hL⟩
  have h := hL₀ x hL
  exact (h.1.norm.eventually (gt_mem_nhds h.2)).mono fun _ hm => hm.le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
