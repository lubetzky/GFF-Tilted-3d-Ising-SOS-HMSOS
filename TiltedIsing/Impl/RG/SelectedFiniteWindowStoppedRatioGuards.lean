-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.FiniteWindowFixedStopTail
import all TiltedIsing.Impl.Reference.FreeRun

/-! # Incoming ratio guards from the stopped ordinary construction -/

public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- Every incoming ratio below the joint stop obeys the small-disc
guard on the selected charts. The guard follows from the ordinary
construction and precedes the sourced shell estimates. -/
theorem selectedStagedStoppedIncomingRatioGuards_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ j < jointStop w, ‖zAt w g j‖ ≤ 1/201 := by
  obtain ⟨κmax,hκmax,H⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨κ,ρ,_,A,K,_,d,_,_,_,_,_,_,_,_,_,hd,H⟩ := H κmax 1 hκmax
  refine ⟨d,hd,fun i g hg => ?_⟩
  rcases eq_or_ne g 0 with rfl | hne
  · refine .of_forall fun L hL => .of_forall fun M j _ => ?_
    have h : zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ 0 j = 0 := by
      simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential]
    rw [h,norm_zero]
    norm_num
  · filter_upwards [H i g (abs_pos.mpr hne) hg] with L hL hpos
    filter_upwards [hL hpos] with M hM
    obtain ⟨v,_,_,hBudget,_⟩ := hM
    obtain ⟨_,q,pure,_,_,_,_,hPrefix,_,_⟩ := hBudget
    exact fun j hj => (hPrefix j hj).2.1

/-- At each fixed depth the cutoff-free ratio inherits the stopped bound.
The finite ratios satisfy the same bound on the eventual cutoff tail. -/
theorem p267CutoffRatioGuards_of_stoppedIncoming
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) {d : ℝ} {Z}
    (hCut : P267RatioCutoffPassage P d Z)
    (hGuard : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ j < jointStop w, ‖zAt w g j‖ ≤ 1/201)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ‖Z i g j L‖ ≤ 1/201 ∧
      ∀ᶠ M : ℕ in atTop, ‖zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ g j‖ ≤ 1/201 := by
  let D := packet7C3SelectedChart P i
  have hSize (k : ℕ) : Tendsto (fun L : ℝ => packet9TorusSize D L k) atTop atTop := by
    have hs : 0 < infraredScale D.shell k :=
      div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
    have hd : 0 < Real.sqrt (referenceLatticeOrientedMatrix D).det :=
      Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)
    have hEq : (fun L : ℝ => packet9TorusSize D L k) = fun L =>
        (infraredScale D.shell k * (Real.sqrt (referenceLatticeOrientedMatrix D).det)⁻¹) * L := by
      funext L
      unfold packet9TorusSize
      ring
    rw [hEq]
    exact (tendsto_const_mul_atTop_of_pos (mul_pos hs (inv_pos.mpr hd))).mpr tendsto_id
  filter_upwards [hGuard i g hg,hCut i g hg j,(hSize 0).eventually_ge_atTop 8,
    (hSize (j+1)).eventually_ge_atTop 8] with L hG hZ h0 h1 hL
  have hWindow : ∀ᶠ M : ℕ in atTop, ‖zAt ⟨D,L,hL,M⟩ g j‖ ≤ 1/201 :=
    (hG hL).mono fun M hM => hM j (Nat.lt_of_succ_le (packet9_le_jointStop_of_torusSize D L hL M (j+1) h0 h1))
  exact ⟨le_of_tendsto (hZ hL).norm hWindow,hWindow⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
