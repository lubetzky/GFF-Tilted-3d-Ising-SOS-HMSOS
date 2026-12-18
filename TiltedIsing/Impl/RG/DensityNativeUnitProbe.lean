-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeBirthTransport
public import TiltedIsing.Impl.Reference.PlaneBirthCarry
public import TiltedIsing.Impl.Reference.PlaneBirthTrack
import all TiltedIsing.Impl.Reference.NativeSourceSymmetry

/-! # The diagonal native unit probe on the four nearest modes -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- In the matching density eigenspace, the four nearest modes have
identical diagonal coefficients. Their average is the single-mode read. -/
theorem finiteLocalValues_nu_eq_twoPointKernel_of_densityQuarterTurn
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {U : Alg (irDim c L)}
    (hU : packet7C3QuarterTurnMap hc hL U = (Complex.I * ((w : ℤ) : ℂ)) • U) :
    (finiteLocalValues c L U).nu w = twoPointKernel c L U (0, 0) w := by
  let K (n : ℤ × ℤ) := twoPointKernel c L U n w
  have hp : Complex.I * ((w : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp [Complex.I_ne_zero]
  have hStep (n : ℤ × ℤ) : K (referenceDensityQuarterTurn n) = K n := by
    have h := packet7C3QuarterTurnMap_twoPointKernel hc hL U n w
    rw [hU, twoPointKernel_smul] at h
    exact mul_left_cancel₀ hp h
  have h₁ : K (-1, 0) = K (0, 0) := hStep (0, 0)
  have h₂ : K (-1, -1) = K (-1, 0) := hStep (-1, 0)
  have h₃ : K (0, -1) = K (-1, -1) := by
    simpa [referenceDensityQuarterTurn] using hStep (-1, -1)
  change (K (0, 0) + K (-1, 0) + K (0, -1) + K (-1, -1)) / 4 = K (0, 0)
  rw [h₃, h₂, h₁]
  ring

/-- The actual diagonal native unit entry uses the four-corner local
read in outgoing units at every admissible period, including zero lag. -/
theorem selectedNativeBirthColumn_eq_fourCorner_outgoing
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      ∀ (w : ℤˣ) (L : ℝ), 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ j t : ℕ,
        let U := if t = j then nativeSourceUnit D g w L j else nativeBirthIterate D g w L j t
        let V := nativeReceivingTransfer D g L j U
        nativeBirthColumn D g w L j t =
          (finiteLocalValues (packet7InitialRadius D) L V).nu w /
            nativeDivisor D g (j + 1) - if t = j then nativeCarry D j g else 0 := by
  obtain ⟨d₁, hd₁, hTransfer⟩ := selectedNativeReceivingTransfer_quarterTurn P
  obtain ⟨d₂, hd₂, hIterate⟩ := selectedBirthIterate_quarterTurn P
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg D w L hL hSide j t U V
  let hc := packet7InitialRadius_pos D
  have hU : packet7C3QuarterTurnMap hc hL U = (Complex.I * ((w : ℤ) : ℂ)) • U := by
    dsimp only [U]
    split_ifs
    · exact quarterTurn_sourceUnit D g w hL j
    · exact hIterate i g (hg.trans_le (min_le_right ..)) w L hL hSide j t
  have hV : packet7C3QuarterTurnMap hc hL V = (Complex.I * ((w : ℤ) : ℂ)) • V := by
    dsimp only [V]
    rw [hTransfer i g (hg.trans_le (min_le_left ..)) L hL hSide j U, hU, map_smul]
  have hRead := finiteLocalValues_nu_eq_twoPointKernel_of_densityQuarterTurn hc hL w hV
  rw [hRead, ← nativeSourceProbe_eq_twoPointKernel]
  by_cases ht : t = j
  · subst t
    simp only [nativeBirthColumn, V, U, ite_true, nativeOutgoingProbe, LinearMap.smul_apply,
      smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm]
  · rw [nativeBirthColumn_eq_read_iterate D g w L ht]
    simp only [V, U, ite_eq_right ht, sub_zero, nativeOutgoingProbe, LinearMap.smul_apply,
      smul_eq_mul, div_eq_mul_inv]
    exact mul_comm _ _

end TiltedIsing.Impl.Reference.Packet7R1
