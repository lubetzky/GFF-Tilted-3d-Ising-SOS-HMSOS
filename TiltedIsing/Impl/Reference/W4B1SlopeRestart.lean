-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
public import TiltedIsing.Impl.Reference.C3WardUVKineticVolume
public import TiltedIsing.Impl.Reference.C3QuarticRestartGeometry
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinarySlopeSymmetry
import Mathlib.Tactic

/-! # Limit relations of the native slopes at the scale-zero restart, uniformly in the member

For the C.3 restart of every selected chart of a small member, on one complex disc of couplings
independent of the chart, the infinite-volume local gradients satisfy the quarter-turn and the
reflect-exchange relations.  The finite-volume identities are the uniform ones of
`nativeSelectedPotential_quarterTurn` and `nativeSelectedPotential_chiralReflection`, and the
existence of the limit of the plus second slope is the uniform one of
`packet7C3WardUVRestart_kinetic_tendsto_on_compact`; the relations pass to the limit because the
limit of the plus second slope exists. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock
open scoped Topology

/-- On the small members and for small couplings, the infinite-volume local gradients of the
scale-zero restart satisfy `grad₁(+).1 = -i grad₁(+).2`, and the reflect-exchange relations
`grad(-).1 = grad(+).1`, `grad(-).2 = -grad(+).2`; the scalar ratio is at most `1/2`. -/
theorem selectedRestart_limitGrad_relations
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d : ℝ, 0 < d ∧ ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ < d →
        let G := packet7C3SelectedChart P i
        let Q := packet7C3Parameters G
        let c := packet7InitialRadius G
        let a := limitLocalValues c (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g)
        (a.grad 1).1 = -Complex.I * (a.grad 1).2 ∧ (a.grad (-1)).1 = (a.grad 1).1 ∧
          (a.grad (-1)).2 = -(a.grad 1).2 ∧ ‖Q.scalarRatio a‖ ≤ 1 / 2 := by
  obtain ⟨S, d₀, M₀, hS, hd₀, hM₀, HG⟩ := packet7C3Selected_restartGeometry support hsupport
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  let K : Set ℝ := Icc (s.val / 2 / Real.sqrt M₀) (s.val / 2 / Real.sqrt d₀)
  have hpos : K ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hM₀)).trans_le h.1
  obtain ⟨R₁, B₁, hR₁, _, HK⟩ :=
    packet7C3WardUVRestart_kinetic_tendsto_on_compact K isCompact_Icc hpos d₀ hd₀
  obtain ⟨dQ, hdQ, HQ⟩ := nativeSelectedPotential_quarterTurn P
  obtain ⟨dF, hdF, HF⟩ := nativeSelectedPotential_chiralReflection P
  refine ⟨min R₁ (min dQ dF), lt_min hR₁ (lt_min hdQ hdF), ?_⟩
  intro i g hg G Q c a
  obtain ⟨hdisc, _, hw⟩ := HG W s b P hs i
  obtain ⟨J, _, _, HJ⟩ := HK G hw hdisc
  obtain ⟨hx, _, hz⟩ := HJ g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_left _ _)))
  have hc2 : 0 < c / 2 := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by linarith
  let V (L : ℝ) := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
  have hEv : ∀ᶠ L : ℝ in atTop,
      ((finiteLocalValues c L (V L)).grad 1).1 =
        -Complex.I * ((finiteLocalValues c L (V L)).grad 1).2 ∧
      ((finiteLocalValues c L (V L)).grad (-1)).1 =
        Complex.I * ((finiteLocalValues c L (V L)).grad (-1)).2 ∧
      ((finiteLocalValues c L (V L)).grad (-1)).2 = -((finiteLocalValues c L (V L)).grad 1).2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / (c / 2))] with L hL hside
    have hSide : 1 ≤ (c / 2) * L := by
      simpa only [mul_comm] using (div_le_iff₀ hc2).mp hside
    have hrot := HQ i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))) L hL hSide 0
    have href := HF i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))) L hL hSide 0
    have hrot' (w : ℤˣ) (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (nativeQuarterTurn n) w =
          (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L (V L) n w :=
      twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
        (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
        (fun w => Complex.I * ((w : ℤ) : ℂ)) (V L) hrot n w
    have href' (n : ℤ × ℤ) :
        twoPointKernel c L (V L) (n.1, -n.2 - 1) (-1) = twoPointKernel c L (V L) n 1 := by
      change twoPointKernel c L (V L) (nativeChiralReflection n) (nativeChiralitySwap 1) = _
      simpa only [one_mul] using twoPointKernel_eq_phase_of_momentumAction nativeChiralReflection
        (nativeChiralReflection_mem_irModes hc hL) nativeChiralitySwap (fun _ => 1) (V L) href n 1
    refine ⟨?_, ?_, nativeFiniteGrad_snd_neg_eq_of_chiralReflection (V L) href'⟩
    · simpa using nativeFiniteGrad_fst_eq_of_quarterTurn (V L) 1 (hrot' 1)
    · simpa using nativeFiniteGrad_fst_eq_of_quarterTurn (V L) (-1) (hrot' (-1))
  have h1 : Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad 1).1) atTop
      (𝓝 (-Complex.I * J g)) :=
    (hx.const_mul (-Complex.I)).congr' (hEv.mono fun L h => h.1.symm)
  have h3 : Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad (-1)).2) atTop
      (𝓝 (-J g)) :=
    hx.neg.congr' (hEv.mono fun L h => h.2.2.symm)
  have h2 : Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad (-1)).1) atTop
      (𝓝 (Complex.I * -J g)) :=
    (h3.const_mul Complex.I).congr' (hEv.mono fun L h => h.2.1.symm)
  have e1 : (a.grad 1).1 = -Complex.I * J g := h1.limUnder_eq
  have e2 : (a.grad 1).2 = J g := hx.limUnder_eq
  have e3 : (a.grad (-1)).2 = -J g := h3.limUnder_eq
  have e4 : (a.grad (-1)).1 = Complex.I * -J g := h2.limUnder_eq
  refine ⟨by rw [e1, e2], ?_, by rw [e3, e2], hz⟩
  rw [e4, e1]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
