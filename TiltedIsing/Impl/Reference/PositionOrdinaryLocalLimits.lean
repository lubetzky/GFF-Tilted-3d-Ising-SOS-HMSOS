-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
import TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import Mathlib.Tactic

/-! # The finite local coordinates on the ordinary comparison prefix -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At an arbitrary receiving depth, the selected finite potential's mass
and three remaining slope limits follow from its signed symmetries and
the plus second kinetic limit. The quartic limit is the independent
four-point input. -/
theorem selectedNativeLocalValuesConverge_of_kinetic_and_quartic
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ j,
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g j
        ∀ {k q : ℂ},
          Tendsto (fun L : ℝ => nativeKineticTestTwo c L (V L)) atTop (𝓝 k) →
          Tendsto (fun L : ℝ => (finiteLocalValues c L (V L)).quartic) atTop (𝓝 q) →
          LocalValuesConverge c V := by
  obtain ⟨dν, hdν, hν⟩ := nativeSelectedPotential_nu_eq_zero P
  obtain ⟨dr, hdr, hRot⟩ := nativeSelectedPotential_quarterTurn P
  obtain ⟨df, hdf, hRef⟩ := nativeSelectedPotential_chiralReflection P
  refine ⟨min dν (min dr df), lt_min hdν (lt_min hdr hdf), ?_⟩
  intro i g hg D c j V k q hK hQ
  have hcHalf := packet7InitialRadius_half_pos D
  have hc : 0 < c := by linarith only [hcHalf]
  have hPeriod : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ (c/2)*L :=
    (eventually_gt_atTop 0).and
      (((tendsto_const_mul_atTop_of_pos hcHalf).mpr tendsto_id).eventually (eventually_ge_atTop 1))
  have hMass : ∀ᶠ L : ℝ in atTop, ∀ w, (finiteLocalValues c L (V L)).nu w = 0 :=
    hPeriod.mono fun L hL w => hν i g (hg.trans_le (min_le_left _ _)) L hL.1 hL.2 j w
  have hSlope :
      ∀ᶠ L : ℝ in atTop, ∀ w : ℤˣ, let F := (finiteLocalValues c L (V L)).grad
        (F w).1 = -Complex.I * (F 1).2 ∧ (F w).2 = ((w : ℤ) : ℂ) * (F 1).2 := by
    filter_upwards [hPeriod] with L hL w
    dsimp only
    have hRotV := hRot i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      L hL.1 hL.2 j
    have hRefV := hRef i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      L hL.1 hL.2 j
    have hrot' (u : ℤˣ) (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (nativeQuarterTurn n) u =
          (Complex.I * ((u : ℤ) : ℂ)) * twoPointKernel c L (V L) n u :=
      twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
        (nativeQuarterTurn_mem_irModes hc hL.1) (Equiv.refl ℤˣ)
        (fun u => Complex.I * ((u : ℤ) : ℂ)) (V L) hRotV n u
    have href' (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (n.1,-n.2-1) (-1) = twoPointKernel c L (V L) n 1 := by
      change twoPointKernel c L (V L) (nativeChiralReflection n) (nativeChiralitySwap 1) = _
      simpa only [one_mul] using twoPointKernel_eq_phase_of_momentumAction nativeChiralReflection
        (nativeChiralReflection_mem_irModes hc hL.1) nativeChiralitySwap (fun _ => 1) (V L) hRefV n 1
    have hNeg := nativeFiniteGrad_snd_neg_eq_of_chiralReflection (V L) href'
    have hRotW := nativeFiniteGrad_fst_eq_of_quarterTurn (V L) w (hrot' w)
    rcases Int.units_eq_one_or w with rfl | rfl
    · simp [hRotW]
    · constructor
      · rw [hRotW, hNeg]
        push_cast
        ring
      · simpa using hNeg
  have hGrad : Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad 1).2) atTop (𝓝 k) := by
    simpa only [nativeKineticTestTwo_eq_grad] using hK
  refine ⟨fun w => ⟨0, tendsto_const_nhds.congr' (hMass.mono fun L hL => (hL w).symm)⟩,
    fun w => ⟨-Complex.I*k, (hGrad.const_mul _).congr' (hSlope.mono fun L hL => (hL w).1.symm)⟩,
    fun w => ⟨((w : ℤ) : ℂ)*k, (hGrad.const_mul _).congr' (hSlope.mono fun L hL => (hL w).2.symm)⟩,
    q, hQ⟩

end TiltedIsing.Impl.Reference.Packet7R1
