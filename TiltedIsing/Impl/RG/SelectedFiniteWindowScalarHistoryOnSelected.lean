-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLocalConvergence
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedQuartic
import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedAuxiliaryQuartic
import TiltedIsing.Impl.Reference.NativeComplexDiscUV

/-! # Common finite-window scalar regularity on the selected run -/

public section

open Filter
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The auxiliary limits, seed summation and density calibration give
the full scalar history guards on the joint-stop telescope tail. -/
theorem selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε Cflat rFlat : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ {m : ℕ} (F : Fourier m), ScalarHistoryRegularity w g F (jointStop w) := by
  obtain ⟨dT,hdT,HT⟩ := packet9_selectedJointStopTelescope_of_flatBeta_and_physicalBall P D₀
    ε Cflat rFlat hε hsmall hCflat hrFlat hFlat hR₀ hBall
  obtain ⟨dK,hdK,HK⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨dQ,hdQ,HQ⟩ := selectedStagedStoppedAuxiliaryQuartic_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨dD,hdD,HD⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨dS,hdS,HS⟩ := selectedFiniteWindowAuxiliarySeed_summable P
  obtain ⟨dG,hdG,HG⟩ := selectedFiniteWindowSeed_slope_tendsto P
  obtain ⟨dU,hdU,HU⟩ := selectedFiniteWindowSeed_quartic_tendsto P
  let d := min (min (min dT dK) (min dQ dD)) (min dS (min dG dU))
  refine ⟨d,lt_min (lt_min (lt_min hdT hdK) (lt_min hdQ hdD)) (lt_min hdS (lt_min hdG hdU)),?_⟩
  intro i g hg
  have hgT := hg.trans_le ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgK := hg.trans_le ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hgQ := hg.trans_le ((min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgD := hg.trans_le ((min_le_left ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hgS := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgG := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgU := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hDensity : ∀ ω : ℤˣ, packet9InitialDensity (packet7C3SelectedChart P i) g ω ≠ 0 := by
    intro ω
    have h := HD i ω (g : ℂ) (by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hgD)
    simpa only [packet9InitialDensity,packet7C3ComplexOutgoingDensity_real] using h.2.1
  filter_upwards [HT i g hgT, HK i g hgK, HQ i g hgQ, HS i g hgS, HG i g hgG, HU i g hgU,
    eventually_ge_atTop (1 : ℝ)] with L hT hK hQ hS hG hU hLarge
  intro hL
  filter_upwards [hT hL,hK hL,hQ hL,hS hL,hG hL,hU hL] with N hT hK hQ hS hG hU
  intro w m F
  obtain ⟨a,ha⟩ := hG
  obtain ⟨q,hq⟩ := hU
  have hLocal := finiteWindowOrdinary_localValuesConverge_of_slope_and_quartic w g 0 hLarge ha hq
  exact packet9_scalarHistoryRegularity_of_stoppedOrdinary w g F (jointStop w) hLarge (hT.2 F)
    hDensity (.of_forall hS) hLocal (fun h => (hT.1 0 h).trans_lt (by norm_num)) hK hQ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
