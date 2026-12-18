-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalCarry
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # The dimensionless carry of the prescribed sine birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The two local replacement carries of the positive sine shell retain
only their dimensionless readout. The fixed trim vanishes and the field
conversion of the incoming quartic charges the ratio variation against
the prescribed quartic activity. -/
theorem KernelChart.item4_sineLocalBirth_carryActivity (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (κ b ε : ℝ) (hε : 0 ≤ ε)
    (ζ q : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (hq : ‖q‖ ≤ ε)
    (v : JetFlowLocalVector × ℂ) :
    let K (i : Bool) := (if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
      else D.embed (k + 1) ⟨v.1.1, v.1.2.1, 0⟩).normalize ζ
    (∑' i, D.item4OutputActivity (k + 1) κ b (K i)) ≤
      ENNReal.ofReal (8 * (‖v.1‖ + ε * ‖v.2‖)) := by
  intro K
  have hlo := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hlo
  have hp : 0 < ‖ζ‖ := by linarith
  have hz : ζ ≠ 0 := norm_pos_iff.mp hp
  have hinv : ‖ζ⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
    linarith
  let s := infraredScale D.shell (k + 1)
  let t := infraredScale D.shell (k + 2)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hst : s / t = 2 := by
    have h := infraredScale_succ D.shell (k + 1)
    change t = s / 2 at h
    rw [h]
    field_simp
  let A : ℝ := ‖v.1‖ + ε * ‖v.2‖
  have hA : 0 ≤ A := add_nonneg (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))
  have hN : ‖v.1‖ ≤ A := le_add_of_nonneg_right (mul_nonneg hε (norm_nonneg _))
  let c : JetLocalCoefficients :=
    ⟨fun w => (2 : ℂ) * (ζ⁻¹ * v.1.1 w), fun w a => ζ⁻¹ * v.1.2.1 w a, 0⟩
  let l : JetLocalCoefficients := ⟨0, 0, v.1.2.2 + 2 * ζ⁻¹ * q * v.2⟩
  have h0 : K false = D.embed (k + 2) c := by
    change (D.embed (k + 1) ⟨v.1.1, v.1.2.1, 0⟩).normalize ζ = _
    rw [D.sineEmbed_normalize_shift hD (k + 1) (k + 2)]
    change D.embed (k + 2) ⟨fun w => (↑(s / t) : ℂ) * (ζ⁻¹ * v.1.1 w),
      fun w a => ζ⁻¹ * v.1.2.1 w a, ζ⁻¹ ^ 2 * 0⟩ = _
    simp only [hst, Complex.ofReal_ofNat, mul_zero, c]
  have h1 : K true = D.embed (k + 2) l := by
    let d := ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2
    have hDq : jetLocalQuartic D.p d = D.embed (k + 2) ⟨0, 0, d⟩ := by
      apply JetKernel.ext_value
      funext n a x
      simp [KernelChart.embed, hD, JetKernel.add, JetKernel.finSum, JetKernel.localize, JetKernel.smul,
        jetLocalQuadratic, JetKernel.onsite]
    change (jetLocalQuartic D.p d).normalize ζ = _
    rw [hDq, D.sineEmbed_normalize_shift hD (k + 2) (k + 2)]
    have he : ζ⁻¹ ^ 2 * d = v.1.2.2 + 2 * ζ⁻¹ * q * v.2 := by
      dsimp only [d]
      field_simp
    simp only [Pi.zero_apply, mul_zero, he, l]
    rfl
  have hν w : ‖v.1.1 w‖ ≤ A :=
    (norm_le_pi_norm _ _).trans ((norm_fst_le _).trans hN)
  have hS w a : ‖v.1.2.1 w a‖ ≤ A :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans hN)))
  have hQ : ‖v.1.2.2‖ ≤ ‖v.1‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hC : ‖jetFlowLocalEncode c‖ ≤ 4 * A := by
    apply (jetPropagatorMark_encode_norm_le c).trans
    apply JetLocalCoefficients.magnitude_le_of_coefficients_le c _ (by positivity)
    · intro w
      simp only [c, norm_mul, Complex.norm_ofNat]
      calc
        _ ≤ 2 * (2 * A) := by gcongr; exact hν w
        _ = _ := by ring
    · intro w a
      simp only [c, norm_mul]
      exact (mul_le_mul hinv (hS w a) (norm_nonneg _) (by norm_num)).trans (by linarith)
    · simp only [c, norm_zero]
      positivity
  have hL : ‖jetFlowLocalEncode l‖ ≤ 4 * A := by
    apply (jetPropagatorMark_encode_norm_le l).trans
    apply JetLocalCoefficients.magnitude_le_of_coefficients_le l _ (by positivity)
    · intro w
      simp only [l, Pi.zero_apply, norm_zero]
      positivity
    · intro w a
      simp only [l, Pi.zero_apply, norm_zero]
      positivity
    · change ‖v.1.2.2 + 2 * ζ⁻¹ * q * v.2‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_ofNat]
      calc
        _ ≤ ‖v.1‖ + 2 * 2 * ε * ‖v.2‖ := by gcongr
        _ ≤ 4 * A := by dsimp only [A]; nlinarith [norm_nonneg v.1]
  have hEmbed (z : JetLocalCoefficients) :
      D.item4OutputActivity (k + 1) κ b (D.embed (k + 2) z) =
        ENNReal.ofReal ‖jetFlowLocalEncode z‖ := by
    rw [KernelChart.item4OutputActivity, D.sineEmbed_rem_eq_zero hD, D.sineEmbed_localReadout hD]
    simp [wickJoinedNormAt, JetKernel.zero]
  rw [tsum_fintype, Fintype.sum_bool, h0, h1, hEmbed, hEmbed]
  exact (add_le_add (ENNReal.ofReal_le_ofReal hL) (ENNReal.ofReal_le_ofReal hC)).trans_eq
    ((ENNReal.ofReal_add (by positivity : 0 ≤ 4 * A) (by positivity : 0 ≤ 4 * A)).symm.trans
      (congrArg ENNReal.ofReal (by ring)))

end TiltedIsing.Impl.RG.Packet3
