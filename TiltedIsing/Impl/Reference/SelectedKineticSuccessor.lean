-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedKineticReconstruction
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticArity
import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # First-shell bound for the actual native kinetic successor -/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The signed sum of the connected kinetic orders is the actual
first successor's stencil. Its finite-period absolute bound uses one
complex disc for the selected charts, the UV guard and the receiving
vacuum guard (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedNativeFirstSuccessor_kinetic_enorm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        ∀ᶠ L : ℝ in atTop,
          let K (n : ℕ) := nativeKineticTestTwo c L (nativeCenteredLogCoefficient D g 1 L 0 0 0 n)
          let J := nativeKineticTestTwo c L
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L)
          HasSum K J ∧ ‖J‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc * C * ‖g‖) := by
  obtain ⟨d,C,hd,hC,H⟩ := selectedOrdinaryKineticSeries_enorm_le P
  obtain ⟨dv,Cv,κv,hdv,_,_,Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨du,Cu,ku,hdu,_,_,U,Uplane,hPlane,Hu⟩ :=
    selectedCenteredZeroInput_signedBudget P 1 zero_lt_one
  refine ⟨min d (min dv du), C, lt_min hd (lt_min hdv hdu), hC, ?_⟩
  intro i g hg D c Q
  simp only [lt_min_iff] at hg
  obtain ⟨hg,hgv,hgu⟩ := hg
  have ht : 0 < c/2 := half_pos (packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [H i g hg, eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D,
    hSide] with L hK hL hn hSide K J
  have hUV := ((Hu i g hgu).2 L hL hSide).2.1
  have hV := (Hv i g 1 hgv hL 0 0 hSide hn (by simp)).2.2
  rw [nativeCenteredOrdinaryWeight_zero] at hV
  have hvac : nativeReceivingVacuum D g L 0 ≠ 0 := hV
  have hsum : HasSum K J := nativeKineticTestTwo_succ_hasSum_of_stencil D g L 0 hUV
    (by simp) hvac hK.1
  exact ⟨hsum, (hsum.enorm_le_of_bounded ENNReal.summable.hasSum fun _ => le_rfl).trans hK.2⟩

end TiltedIsing.Impl.Reference.Packet7R1
