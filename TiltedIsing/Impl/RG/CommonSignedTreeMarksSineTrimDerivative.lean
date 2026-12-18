-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorTrimDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # The fixed sine remainder as a continuous linear map -/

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

/-- The sine embedding is linear from the seven coordinate fields into
the full kernel chart at the specified shell. -/
private theorem sineEmbed_exists_clm (D : KernelChart) (hD : D.loc = .sine) (k : ℕ) (κ b : ℝ)
    (hb : 0 < b) :
    let s := infraredScale D.shell k
    let Q : JetKernelTreeNormParameters := ⟨κ, b, s, hb, div_pos D.shell.dStar.property (by positivity)⟩
    ∃ L : JetFlowLocalVector →L[ℂ] JetKernelTreeFullSpace D.p Q,
      ∀ v, (L v).val = D.embed k (jetFlowLocalDecode v) := by
  intro s Q
  obtain ⟨C, _, hC⟩ := D.sineEmbed_normAt_le_at_scale hD k κ b
  have hfin (v : JetFlowLocalVector) : (D.embed k (jetFlowLocalDecode v)).FiniteAt κ b s :=
    (hC (jetFlowLocalDecode v)).trans_lt ENNReal.ofReal_lt_top
  let F (v : JetFlowLocalVector) : JetKernelTreeFullSpace D.p Q := ⟨_, hfin v⟩
  have hval (v : JetFlowLocalVector) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      (F v).val.value n a x = sineEmbedValueCLM D k n a x v :=
    (sineEmbedValueCLM_apply D hD k n a x (jetFlowLocalDecode v)).symm
  have ha (u v : JetFlowLocalVector) : F (u + v) = F u + F v := by
    apply Subtype.ext
    apply JetKernel.ext_value
    funext n a x
    change (F (u + v)).val.value n a x = (F u).val.value n a x + (F v).val.value n a x
    rw [hval, hval, hval, map_add]
  have hm (c : ℂ) (v : JetFlowLocalVector) : F (c • v) = c • F v := by
    apply Subtype.ext
    apply JetKernel.ext_value
    funext n a x
    change (F (c • v)).val.value n a x = c * (F v).val.value n a x
    rw [hval, hval, map_smul]
    rfl
  let L : JetFlowLocalVector →ₗ[ℂ] JetKernelTreeFullSpace D.p Q :=
    { toFun := F, map_add' := ha, map_smul' := hm }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

/-- The sine remainder first subtracts the literal embedded local
readout and then applies the same fixed sampler as the Taylor chart. -/
theorem KernelChart.sineRem_exists_clm
    (D : KernelChart) (hD : D.loc = .sine) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cS, cap, hcS, hcap, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P
  have hθ : 0 < Q.κ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := htrim κ hκ hκcap
  have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 1) := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A (j + 1)
  let C := 6 * cS * max M₁ M₂
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans (hM₁.trans (le_max_left _ _)))
  have hbnd (V : JetKernel D.p) : (V.trim D.shell (j + 1)).normAt P.κ P.ρ P.s ≤
      ENNReal.ofReal C * V.normAt Q.κ Q.ρ Q.s := by
    have h := htrim D.shell j hvalid b D.p V
    rw [V.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ D.shell j] at h
    exact h
  obtain ⟨T, hT⟩ := jetFixedTrim_exists_clm_of_normBound P Q hθ D.shell (j + 1) hvalid C hC hbnd
  obtain ⟨_, R, _, hR, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hθ hb
  obtain ⟨E, hE⟩ := sineEmbed_exists_clm D hD (j + 1) Q.κ b (zero_lt_one.trans_le hb)
  let U : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q :=
    ContinuousLinearMap.id ℂ _ - E.comp R
  have he (V : JetKernelTreeFullSpace D.p Q) : (E (R V)).val = D.embed (j + 1) (V.val.localReadout s) := by
    rw [hE, hR]
    rfl
  refine ⟨T.comp U, fun V => ?_⟩
  change (T (U V)).val = _
  rw [hT]
  have hu : (U V).val = V.val.add (((E (R V)).val).smul (-1)) := rfl
  rw [hu, he]
  unfold KernelChart.rem
  rw [hD]

/-- A signed full action differential transports through the fixed
sine subtraction and sampling, including the variation of its local
readout. Each marked summand uses the same map as the total action. -/
theorem KernelChart.sineRem_hasFDerivAt_of_actionDerivative
    (D : KernelChart) (hD : D.loc = .sine) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type}
          (B : E → JetKernelTreeFullSpace D.p Q) (dB : E →L[ℂ] JetKernelTreeFullSpace D.p Q)
          (x : E) (M : I → E → JetKernelTreeFullSpace D.p Q),
          HasFDerivAt B dB x → (∀ v : E, HasSum (fun a => M a v) (dB v)) →
          ∃ (F : E → JetKernelTreeFullSpace D.p P) (dF : E →L[ℂ] JetKernelTreeFullSpace D.p P)
            (N : I → E → JetKernelTreeFullSpace D.p P),
            (∀ y, (F y).val = D.rem (j + 1) (B y).val) ∧
            (∀ a v, (N a v).val = D.rem (j + 1) (M a v).val) ∧
            HasFDerivAt F dF x ∧ ∀ v, HasSum (fun a => N a v) (dF v) := by
  obtain ⟨cap, hcap, hL⟩ := D.sineRem_exists_clm hD A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap j b hb s hs Q P E _ _ I B dB x M hd hm
  obtain ⟨L, hL⟩ := hL hκ hκcap j hb
  exact ⟨fun y => L (B y), L.comp dB, fun a v => L (M a v),
    fun y => hL (B y), fun a v => hL (M a v), L.hasFDerivAt.comp x hd, fun v => L.hasSum (hm v)⟩

end TiltedIsing.Impl.RG.Packet3
