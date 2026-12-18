-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuaOnSelected
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixVacuumBound
import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumZeroFree
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseVacuum
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Vacuum lower bounds at a fixed position period -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet7R1

/-- At fixed position period a strictly smaller ordinary cap keeps every
outgoing regular vacuum bounded away from zero independently of the UV cutoff. -/
theorem packet9FixedPrefix_vacuumNorm_succ_ge_of_ordinaryCap
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ > (0 : ℝ),
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u L : ℝ) (hL : 0 < L)
      (M j : ℕ) {m : ℕ} (F : Fourier m) (H κ : ℝ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let a := packet9PreparedShellCoordinates w u F j 0
      j < jointStop w → ‖zAt w u j‖ ≤ 1 / 2 →
      20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ →
      stagedOrdinaryNuExt w H κ j a ≤ ENNReal.ofReal t₀ →
      scalarPart (W w u F j 0) ≠ 0 →
      (1 / 2 : ℝ)^(4 * irDim (packet7InitialRadius D) L + 1) ≤
        ‖scalarPart (W w u F (j + 1) 0)‖ := by
  obtain ⟨t, ht, hLog⟩ := stagedVacuumLog_summable_of_ordinaryCap_of_fieldWeightFloor P
    (packet9StagedVacuumFieldWeightFloor_holds P)
  refine ⟨t / 2, div_pos ht (by norm_num), ?_⟩
  intro i u L hL M j m F H κ D w a hj hz hH hκ hCap hVac
  have hD : packet7InitialRadius D / 2 ≤ 1 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  let X := substitute (packet9ShellOfCoordinates a)
  have hX : scalarPart X = 0 := by
    dsimp only [X, a]
    rw [scalarPart_substitute, preparedInput_regular w u F j 0 hj]
    exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _
      (scalarPart_logNormalized hVac)
  have he : Packet9ReferenceEven (packet9ShellOfCoordinates a) := by
    apply stagedShell_even_of_odd_coord_zero
    intro S hS
    rw [stagedShell_coord]
    exact packet9PreparedShellCoordinates_odd w u F j 0 S hS
  have hEven : parityMap _ (splitAlg X) = splitAlg X := by
    unfold Packet9ReferenceEven at he
    unfold X splitAlg substitute
    rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_exteriorMap, he]
  rw [← stagedBaseVacuum_eq_scalarPart_W w u F j hj]
  change _ ≤ ‖scalarPart (partialWick (stagedStepCov w u j) (expTrunc X))‖
  apply packet9FixedPrefix_vacuumNorm_ge_of_zeroFree
  intro z hZ
  by_cases hz0 : z = 0
  · simp [hz0, expTrunc_zero, partialWick_one, scalarPart_one]
  have hzn : ‖z‖ₑ ≤ ENNReal.ofReal 2 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hZ
  have hc : stagedOrdinaryNuExt w H κ j (z • a) ≤ ENNReal.ofReal t := by
    calc
      _ ≤ ‖z‖ₑ * stagedOrdinaryNuExt w H κ j a := stagedOrdinaryNuExt_smul_le w H κ j z hz0 a
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (t/2) := mul_le_mul' hzn hCap
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num)]
  have hs := hLog i u j L hL M hz (staged_side_ge_one_before_stop w hD j hj)
    κ H hκ hH (z • a) hc
  have hx : substitute (packet9ShellOfCoordinates (z • a)) = z • X := by
    change substitute (stagedShellLin w (z • a)) = _
    rw [map_smul, map_smul]
    rfl
  rw [hx] at hs
  have h := stagedVacuum_ne_zero_on_unitDisc_of_vacuumLog (stagedStepCov w u j)
    (X := z • X) (by rw [map_smul, hX, smul_zero]) (by simp only [map_smul, hEven])
    hs (z := 1) (by simp)
  simpa only [one_smul] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
