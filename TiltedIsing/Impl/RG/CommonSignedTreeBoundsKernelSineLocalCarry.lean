-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import Mathlib.Tactic

/-! # Exact carry of local insertions on the sine chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- All seven dimensionless coordinates of a sine embedding are read
back at the scale of its embedding. The sine slopes are read from the
actual differentiated symbol. -/
theorem KernelChart.sineEmbed_localReadout (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (c : JetLocalCoefficients) :
    (D.embed k c).localReadout (infraredScale D.shell k) = c := by
  letI sampler : JetSamplingKernel := D.sampler
  let s := infraredScale D.shell k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let z : JetLocalCoefficients := ⟨c.nu, 0, c.quartic⟩
  let K := JetKernel.localize D.p s z
  let F (wa : Fin 2 × Fin 2) := (sineSlope D.p wa.1 wa.2).smul (c.slope wa.1 wa.2)
  let T := JetKernel.finSum F
  have he : D.embed k c = K.add T := by simp only [KernelChart.embed, hD, K, T, F, z, s]; rfl
  have hf (wa : Fin 2 × Fin 2) : (sineSlope D.p wa.1 wa.2).FiniteAt 1 1 s := sineSlope_finiteAt _ _ _ _ _ _
  have hF wa : (F wa).FiniteAt 1 1 s := by
    change (F wa).normAt 1 1 s < ⊤
    rw [show F wa = (sineSlope D.p wa.1 wa.2).smul (c.slope wa.1 wa.2) from rfl,
      JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf wa)
  have hT : T.FiniteAt 1 1 s :=
    (JetKernel.finSum_normAt_le F 1 1 s hs.le).trans_lt
      (ENNReal.sum_lt_top.mpr (fun wa _ => hF wa))
  have hread := jetPropagatorMark_readout_finSum (fun wa : Fin 2 × Fin 2 =>
    sineSlope D.p wa.1 wa.2) (fun wa => c.slope wa.1 wa.2) 1 1 s s zero_lt_one zero_lt_one hs hf
  change jetFlowLocalEncode (T.localReadout s) = _ at hread
  simp_rw [sineSlope_localReadout] at hread
  have hn (w : Fin 2) : (T.localReadout s).nu w = 0 :=
    by simpa [jetFlowLocalEncode, Prod.fst_sum] using congrArg (fun u : JetFlowLocalVector => u.1 w) hread
  have hq : (T.localReadout s).quartic = 0 :=
    by simpa [jetFlowLocalEncode, Prod.snd_sum] using congrArg (fun u : JetFlowLocalVector => u.2.2) hread
  have hv (w a : Fin 2) : (T.localReadout s).slope w a = c.slope w a := by
    have hh := congrArg (fun u : JetFlowLocalVector => u.2.1 w a) hread
    change (T.localReadout s).slope w a = _ at hh
    rw [hh]
    change (∑ wa : Fin 2 × Fin 2, c.slope wa.1 wa.2 *
      (if wa.1 = w ∧ wa.2 = a then (1 : ℂ) else 0)) = _
    rw [Finset.sum_eq_single (w, a)]
    · simp
    · intro wa _ hwa
      have hn' : ¬ (wa.1 = w ∧ wa.2 = a) := fun h => hwa (Prod.ext h.1 h.2)
      simp [hn']
    · simp
  have hK : K.FiniteAt 1 1 s := JetKernel.localize_finiteAt _ _ _ _ _
  rw [he, JetKernel.FiniteAt.localReadout_add hK hT zero_lt_one zero_lt_one hs,
    show K.localReadout s = z from JetKernel.localReadout_localize _ _ hs.ne' _]
  have ht : T.localReadout s = ⟨0, c.slope, 0⟩ := by
    have he : jetFlowLocalEncode (T.localReadout s) = (0, c.slope, 0) :=
      Prod.ext (funext hn) (Prod.ext (funext (fun w => funext (hv w))) hq)
    exact congrArg jetFlowLocalDecode he
  rw [ht]
  cases c
  simp [z, JetLocalCoefficients.add]

/-- The literal local sine embedding is killed by the fixed remainder
on the shell where its coefficients are read. -/
theorem KernelChart.sineEmbed_rem_eq_zero (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (c : JetLocalCoefficients) :
    D.rem k (D.embed k c) = JetKernel.zero D.p := by
  letI sampler : JetSamplingKernel := D.sampler
  unfold KernelChart.rem
  rw [hD, D.sineEmbed_localReadout hD]
  have hz : (D.embed k c).add ((D.embed k c).smul (-1)) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
  rw [hz]
  exact (show (JetKernel.zero D.p).IsIrrelevant from
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩).trim_eq _ _

private theorem localMass_at_scale_value {p} (w : Fin 2) (c e : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (jetLocalQuadratic p w JetMultiIndex.zero (e * c)).value n a x =
      e * (jetLocalQuadratic p w JetMultiIndex.zero c).value n a x := by
  simp only [jetLocalQuadratic, JetKernel.onsite]
  split_ifs <;> ring

/-- Shifting a local insertion to a different shell and changing field
units preserves its sine-embedded form. The mass has its dimensional
scale ratio, the slopes a single inverse field ratio, and the quartic
two inverse field ratios. -/
theorem KernelChart.sineEmbed_normalize_shift (D : KernelChart) (hD : D.loc = .sine)
    (j k : ℕ) (c : JetLocalCoefficients) (ζ : ℂ) :
    (D.embed j c).normalize ζ = D.embed k
      ⟨fun w => (↑(infraredScale D.shell j / infraredScale D.shell k) : ℂ) * (ζ⁻¹ * c.nu w),
        fun w a => ζ⁻¹ * c.slope w a, ζ⁻¹ ^ 2 * c.quartic⟩ := by
  let s := infraredScale D.shell j
  let t := infraredScale D.shell k
  have ht₀ : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast ht₀.ne'
  have hst : (t : ℂ) * (↑(s / t) : ℂ) = (s : ℂ) := by
    rw [Complex.ofReal_div, ← mul_div_assoc, mul_div_cancel_left₀ _ ht]
  apply JetKernel.ext_value
  funext n a x
  have hzero w e : (jetLocalQuadratic D.p w (JetMultiIndex.unit e) 0).value n a x = 0 := by
    simp [jetLocalQuadratic, JetKernel.onsite]
  simp only [KernelChart.embed, hD, JetKernel.normalize, JetKernel.localize, JetKernel.add,
    JetKernel.finSum, JetKernel.smul, mul_zero, hzero, Finset.sum_const_zero, add_zero]
  change ζ⁻¹ ^ (n / 2) *
      (((∑ w, (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.nu w)).value n a x) +
        (jetLocalQuartic D.p c.quartic).value n a x) +
        ∑ wa : Fin 2 × Fin 2, c.slope wa.1 wa.2 * (sineSlope D.p wa.1 wa.2).value n a x) =
    ((∑ w, (jetLocalQuadratic D.p w JetMultiIndex.zero
      ((t : ℂ) * ((↑(s / t) : ℂ) * (ζ⁻¹ * c.nu w)))).value n a x) +
      (jetLocalQuartic D.p (ζ⁻¹ ^ 2 * c.quartic)).value n a x) +
      ∑ wa : Fin 2 × Fin 2, (ζ⁻¹ * c.slope wa.1 wa.2) * (sineSlope D.p wa.1 wa.2).value n a x
  have hq : ζ⁻¹ ^ (n / 2) * (jetLocalQuartic D.p c.quartic).value n a x =
      (jetLocalQuartic D.p (ζ⁻¹ ^ 2 * c.quartic)).value n a x := by
    have he : (jetLocalQuartic D.p c.quartic).normalize ζ =
        jetLocalQuartic D.p (ζ⁻¹ ^ 2 * c.quartic) := by
      simpa only [inv_inv] using oldUnitQuartic_eq D.p ζ⁻¹ c.quartic
    exact congrArg (fun K => K.value n a x) he
  have hm (w : Fin 2) :
      ζ⁻¹ ^ (n / 2) * (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.nu w)).value n a x =
        (jetLocalQuadratic D.p w JetMultiIndex.zero
          ((t : ℂ) * ((↑(s / t) : ℂ) * (ζ⁻¹ * c.nu w)))).value n a x := by
    have hscale : (t : ℂ) * ((↑(s / t) : ℂ) * (ζ⁻¹ * c.nu w)) =
        ζ⁻¹ * ((s : ℂ) * c.nu w) := by rw [← mul_assoc, hst]; ring
    rw [hscale, localMass_at_scale_value w ((s : ℂ) * c.nu w) ζ⁻¹ n a x]
    by_cases hn : n = 2
    · subst n
      simp
    · simp [jetLocalQuadratic, JetKernel.onsite, hn]
  have hv (wa : Fin 2 × Fin 2) :
      ζ⁻¹ ^ (n / 2) * (c.slope wa.1 wa.2 * (sineSlope D.p wa.1 wa.2).value n a x) =
        (ζ⁻¹ * c.slope wa.1 wa.2) * (sineSlope D.p wa.1 wa.2).value n a x := by
    by_cases hn : n = 2
    · subst n
      simp [mul_assoc]
    · rw [sineSlope_value_eq_zero_of_ne_two _ _ _ hn, mul_zero, mul_zero, mul_zero]
  simp only [mul_add, Finset.mul_sum, hm, hq, hv]

/-- Local insertions have zero fixed remainder under their actual
change of field units and output shell. -/
theorem KernelChart.sineEmbed_normalize_rem_eq_zero (D : KernelChart) (hD : D.loc = .sine)
    (j k : ℕ) (c : JetLocalCoefficients) (ζ : ℂ) :
    D.rem k ((D.embed j c).normalize ζ) = JetKernel.zero D.p := by
  rw [D.sineEmbed_normalize_shift hD]
  exact D.sineEmbed_rem_eq_zero hD _ _

end TiltedIsing.Impl.RG.Packet3
