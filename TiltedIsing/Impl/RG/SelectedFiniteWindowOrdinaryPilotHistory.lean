-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryUVWardSeries
import TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

/-! # The actual ordinary history of the finite window -/

public section

open Filter
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 Grassmann TwoBlock GMT20Parameters

/-- The calibrated ordinary seed agrees with the physical zero-amplitude
UV logarithm on one disc. The identification propagates under the
finite-window recursion with its own selected ratios. -/
theorem selectedFiniteWindow_pilotZero_eq_ordinary_on_disc
    {W₀ : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W₀ support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > (0 : ℝ), ∀ (i : W₀.weights × DressedSourceParameter s.val b)
      (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          scalarPart (packet9PilotAmplitudeHistory w g J 0 0) ≠ 0 ∧
          ∀ j, logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j L := by
  let lo := s.val / (4*(1+b*s.val))
  have hlo : 0 < lo := div_pos s.property (by positivity [P.hb, s.property])
  obtain ⟨d, hd, H⟩ := selectedFiniteWindow_ordinaryWardOrders_on_compact
    (hi := 1/2) hlo (pow_pos s.property 2) ε hε hsmall
  refine ⟨d, hd, ?_⟩
  intro i g hg D
  have hW := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant := by
    rw [← (packet7C3Parameters D).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
  obtain ⟨hs, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  obtain ⟨A, B, E, _, _, _, hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds _ 0 hs le_rfl
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ (packet7InitialRadius D/2)*L :=
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 1
  filter_upwards [hSide] with L hT
  intro hL
  let : Fact (0 < (packet7InitialRadius D/2)*L) := ⟨mul_pos hs hL⟩
  have hPot := hPotential _ (mul_pos hs hL) hT
  have hOrders := H D hW hDisc g L hg hL hT
  have hCast : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hCast.eventually hOrders, hCast.eventually (eventually_ge_atTop (k+2))]
    with N hN hLarge
  intro w m J
  let n : ℕ := ((N : ℤ)-k-1).toNat
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hCut : (N : ℤ) = (n : ℤ)+k+1 := by dsimp [n]; omega
  have hSeed := finiteWindow_ordinarySeed_eq_uvLog_of_wardOrders w g k top n hn hk hCut
    (hTop L hL n) hT hPot.continuous hPot.even hN.1 hN.2
  have hZero : packet9PilotAmplitudeHistory w g J 0 0 =
      gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) L N := by
    have hW := packet9PilotUVModeWeight_allModes_eq_W_zero w g J (0 : Fin m → ℂ)
    change packet9PilotUVModeWeight w g J (fun e => e) (fun _ _ => (0 : ℂ)) = _ at hW
    change packet9PilotUVModeWeight w g J (fun e => e) (fun _ _ => (0 : ℂ)) = _
    refine hW.trans ?_
    change gmt20SignedUVWeight _ _ _ _ (g : ℂ) _ L (N : ℤ) 0 = _
    exact gmt20SignedUVWeight_zero _ _ _ _ _ _ _ _
  refine ⟨hZero.symm ▸ hN.1, ?_⟩
  apply finiteWindow_logNormalized_pilotZero_eq_ordinary_of_seed
  rw [hZero]
  exact hSeed.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
