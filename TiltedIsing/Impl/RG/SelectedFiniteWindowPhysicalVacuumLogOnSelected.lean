-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorVacuum
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory
import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedRatioGuards

/-! # The physical ordinary vacuum log on the selected trajectory -/

public section

open Filter
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The physical ordinary vacuum series is summable at each fixed
depth on a common selected coupling disc. -/
theorem selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat dZ : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let w : Window := ⟨D,L,hL,N⟩
        let z := zAt w g j
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z
            (logNormalized (packet9PilotAmplitudeHistory w g
              (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) := by
  obtain ⟨Γ,θ,_,hθ,HLog⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_ordinarySuccessorTable P
  let ε := 1/(2*θ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨ρ₀,hρ₀,HO⟩ := selectedFiniteWindow_ordinarySuccessorTables_of_flatBeta P D₀
    1 Cflat rFlat dZ ε hε one_pos hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρ₀ (16*Real.sqrt Γ)
  obtain ⟨η,dO,hη,_,hdO,HO⟩ := HO ρ (le_max_left ..)
  let ε₀ : ℝ := (64*(1+Real.sqrt 1000))⁻¹
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hsmall : Real.sqrt 1000 * ε₀ ≤ 1/64 := by
    dsimp only [ε₀]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨dP,hdP,HP⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε₀ hε₀ hsmall
  obtain ⟨dG,hdG,HG⟩ := selectedStagedStoppedIncomingRatioGuards_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  refine ⟨min dO (min dP dG),lt_min hdO (lt_min hdP hdG),?_⟩
  intro i g hg j
  obtain ⟨O,hO⟩ := HO i g (hg.trans_le (min_le_left ..)) η η le_rfl le_rfl j
  have hPrice : ENNReal.ofReal θ * (∑' p, envelopeActivity ρ 1 j O.price p) ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl hO.le).trans_eq ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    have h : θ*ε = (2 : ℝ)⁻¹ := by dsimp only [ε]; field_simp
    rw [h,ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_ofNat]
  refine HLog i g j η η ρ hη.le (hρ₀.trans_le (le_max_left ..)) (le_max_right ..) O hPrice ?_
  have hPilot := HP i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hGuard := HG i g (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
  filter_upwards [hPilot,hGuard,packet8_fixedShell_eventually_lt_jointStop (packet7C3SelectedChart P i) j]
    with L hP hG hStop
  intro hL
  filter_upwards [hP hL,hG hL] with N hP hG
  exact ⟨(hG j (hStop hL N)).trans (by norm_num),(hP Fin.elim0).2 j⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
