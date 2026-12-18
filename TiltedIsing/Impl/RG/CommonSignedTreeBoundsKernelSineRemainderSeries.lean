-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Signed summation through the fixed sine remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private noncomputable def sineEmbedValueCLM (D : KernelChart) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) : JetFlowLocalVector →L[ℂ] ℂ :=
  let s := infraredScale D.shell k
  let N (w : Fin 2) : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℂ _ _)
  let P : JetFlowLocalVector →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin 2 → Fin 2 → ℂ) ℂ).comp
      (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) ((Fin 2 → Fin 2 → ℂ) × ℂ))
  let S (wa : Fin 2 × Fin 2) : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (φ := fun _ : Fin 2 => ℂ) wa.2).comp
      ((ContinuousLinearMap.proj (φ := fun _ : Fin 2 => Fin 2 → ℂ) wa.1).comp P)
  let Q : JetFlowLocalVector →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  (∑ w, (jetLocalQuadratic D.p w JetMultiIndex.zero (s : ℂ)).value n a x • N w) +
    (∑ wa : Fin 2 × Fin 2, (sineSlope D.p wa.1 wa.2).value n a x • S wa) +
    (jetLocalQuartic D.p 1).value n a x • Q

private theorem sineEmbedValueCLM_apply (D : KernelChart) (hD : D.loc = .sine) (k n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (v : JetLocalCoefficients) :
    sineEmbedValueCLM D k n a x (jetFlowLocalEncode v) = (D.embed k v).value n a x := by
  unfold sineEmbedValueCLM KernelChart.embed
  rw [hD]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, jetFlowLocalEncode,
    JetKernel.localize, JetKernel.add, JetKernel.finSum, JetKernel.smul, mul_zero]
  simp only [jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, zero_mul,
    dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
  have hm (w : Fin 2) :
      (if hn : n = 2 then if ∀ i j, x i = x j then
        (infraredScale D.shell k : ℂ) *
          jetWordDelta (jetQuadraticWord w JetMultiIndex.zero) (a ∘ Fin.cast hn.symm)
        else 0 else 0) * v.nu w =
      if hn : n = 2 then if ∀ i j, x i = x j then
        ((infraredScale D.shell k : ℂ) * v.nu w) *
          jetWordDelta (jetQuadraticWord w JetMultiIndex.zero) (a ∘ Fin.cast hn.symm)
        else 0 else 0 := by split_ifs <;> ring
  simp_rw [hm, mul_comm _ (v.slope _ _)]
  split_ifs <;> ring

/-- Stronger-rate absolute mass permits signed summation through the
fixed sine remainder. The readout and all seven embedded coefficients
are summed before applying the linear fixed sampler. -/
theorem KernelChart.sineRem_tsum_of_sum_normAt_lt_top (D : KernelChart) (hD : D.loc = .sine)
    {I : Type} (K : I → JetKernel D.p) (k : ℕ) (κ b : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b)
    (hvalid : @JetSamplingKernel.Valid D.sampler D.shell k)
    (hK : (∑' i, (K i).normAt κ b (infraredScale D.shell k)) < ⊤) :
    JetKernel.tsum (fun i => D.rem k (K i)) = D.rem k (JetKernel.tsum K) := by
  letI sampler : JetSamplingKernel := D.sampler
  let s := infraredScale D.shell k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  let P : JetKernelTreeNormParameters := ⟨κ, b, s, hbpos, hs⟩
  let u (i : I) : JetKernelTreeFullSpace D.p P := ⟨K i, (ENNReal.le_tsum i).trans_lt hK⟩
  have hu : Summable (fun i => ‖u i‖) := ENNReal.summable_toReal hK.ne
  obtain ⟨C, F, hC, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) P hκ hb
  obtain ⟨M, hM, hEmbed⟩ := D.sineEmbed_normAt_le_at_scale hD k κ b
  obtain ⟨Q, hQ, hread⟩ := jetLocalReadout_norm_bound κ hκ
  let B := JetKernel.tsum K
  have hRead : HasSum (fun i => jetFlowLocalEncode ((K i).localReadout s))
      (jetFlowLocalEncode (B.localReadout s)) := by
    simpa only [hF, jetKernelTreeFullSpace_tsum_val P u hu] using F.hasSum hu.of_norm.hasSum
  let V (J : JetKernel D.p) := D.embed k (J.localReadout s)
  let U (J : JetKernel D.p) := J.add ((V J).smul (-1))
  have hU : JetKernel.tsum (fun i => U (K i)) = U B := by
    apply JetKernel.ext_value
    funext n a x
    have he := (sineEmbedValueCLM D k n a x).hasSum hRead
    simp only [sineEmbedValueCLM_apply D hD] at he
    have hk := (jetKernelTree_coefficient_summable_all K κ b s hbpos hs hK n a x).hasSum
    exact (hk.add (he.mul_left (-1))).tsum_eq
  let L := M * (Q * b⁻¹ ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hbnd (i : I) : (U (K i)).normAt κ b s ≤
      ENNReal.ofReal (1 + L) * (K i).normAt κ b s := by
    have hl := hEmbed ((K i).localReadout s)
    rw [ENNReal.ofReal_mul hM.le] at hl
    have hr := hread D.p (K i) b s hb hs (u i).property
    have hV : (V (K i)).normAt κ b s ≤ ENNReal.ofReal L * (K i).normAt κ b s := by
      refine (hl.trans (mul_le_mul_right hr _)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
    dsimp only [U]
    apply ((K i).add_normAt_le _ κ b s hs.le).trans
    rw [JetKernel.smul_normAt, norm_neg, norm_one, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_add zero_le_one hL, add_mul, ENNReal.ofReal_one, one_mul]
    exact add_le_add_right hV _
  have hfin : (∑' i, (U (K i)).normAt κ b s) < ⊤ := by
    apply (ENNReal.tsum_le_tsum hbnd).trans_lt
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK
  have ht := (JetKernel.trim_tsum_of_sum_normAt_lt_top (fun i => U (K i)) κ b s
    hκ hbpos hs hfin D.shell k hvalid).symm
  rw [hU] at ht
  simpa only [KernelChart.rem, hD, U, V, s] using ht

end TiltedIsing.Impl.RG.Packet3
