-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2TwoShell
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Tactic

/-! # The ordinary degree budget of the second native source contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- Derive the actual second input bound from the first shell control,
the cold endpoint, and the generated reference ratio. The local
readout is estimated on the same first raw kernel as the trim. -/
theorem physicalT2_secondOrdinaryMass_of_firstShell
    {c₁ cΓ L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) :
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ ρ, 1 ≤ ρ →
      ∃ C > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (x : ℝ), 0 ≤ x →
      let θ := Real.sqrt 2 * κ
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let ζ := PhysicalT2BulkHistory.divisor A V 0
      (∀ w a, ‖(physicalKernelChart A false).unitJet w a‖ ≤ U) →
      SourceRGShellBounds D 0 θ c₁ cΓ (g 0) →
      (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1 →
      (2 * ‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1 →
      ‖ζ-1‖ ≤ 1/96 → ‖ζ-1‖ ≤ L*x → (c₁/cΓ)*x ≤ 1 →
      V.normAt θ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
      (PhysicalT2BulkHistory.input A V 1).normAt κ ρ (infraredScale D.shell 1) ≤ ENNReal.ofReal (C*x) := by
  letI physicalT2SecondOrdinarySampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨S,κ₀,hS,hκ₀,hT⟩ := JetKernel.trim_normAt_le
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκ₀' ρ hρ₁
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  let θ := Real.sqrt 2 * κ
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨P,hP,hPRead⟩ := jetLocalReadout_norm_bound θ hθ
  obtain ⟨M₁,M₂,hM₁,hM₂,hTrim⟩ := hT κ hκ hκ₀'
  let M := 6*S*max M₁ M₂
  have hM : 0 < M := by
    have := hM₁.trans (le_max_left M₁ M₂)
    unfold M
    positivity
  let E := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  have hE : 0 < E := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have : 0 ≤ jetKernelOneStepSelfConstant := by linarith
    unfold E
    positivity
  let a := P*ρ⁻¹^2*E
  have ha : 0 ≤ a := by unfold a; positivity
  let l := 4*(a+L*U)
  have hl : 0 ≤ l := by unfold l; positivity
  let C₂ := 1 + M*E + (6*ρ^2+ρ^4)*l
  refine ⟨C₂,by unfold C₂; positivity,?_⟩
  intro A V x hx θ' D g ζ hUnit hShell hResOne hRes hζ hRatio hSmall hV
  let C := physicalKernelChart A false
  let s := infraredScale D.shell 1
  let N := PhysicalT2BulkHistory.normalized A V 1
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hN : N.normAt θ ρ s ≤ ENNReal.ofReal (E*x) := by
    have hraw := PhysicalT2BulkHistory.raw_eq A V 0
    rw [show PhysicalT2BulkHistory.input A V 0 = V from physicalT2_firstInput A V _] at hraw
    change ((PhysicalT2BulkHistory.raw A V 0).normalize ζ).normAt θ ρ s ≤ _
    rw [hraw]
    exact physicalT2_normalizedStep_norm_le D g 0 V ζ hρ hShell hζ hRes hx hSmall hV
  let raw := PhysicalT2BulkHistory.raw A V 0
  have hRaw : raw.normAt θ ρ s ≤ ENNReal.ofReal (E*x) := by
    have he := PhysicalT2BulkHistory.raw_eq A V 0
    rw [show PhysicalT2BulkHistory.input A V 0 = V from physicalT2_firstInput A V _] at he
    have hReserveOne : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 := hResOne
    have h := physicalT2_normalizedStep_norm_le D g 0 V 1 hρ hShell (by simp)
      (by simpa only [norm_one,mul_one] using hReserveOne) hx hSmall hV
    rw [← he] at h
    have hone : raw.normalize 1 = raw := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.normalize]
    change (raw.normalize 1).normAt θ ρ s ≤ _ at h
    exact hone ▸ h
  let v := raw.localReadout s
  let f := jetFlowLocalEncode v
  have hf : ‖f‖ ≤ a*x := by
    have h := (hPRead D.shell.p raw ρ s hρ₁ hs (hRaw.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul_right hRaw (ENNReal.ofReal (P*ρ⁻¹^2)))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ P*ρ⁻¹^2)] at h
    exact (jetFlowLocalEncode_norm_le_magnitude _).trans
      (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h).trans_eq (by unfold a; ring))
  let J := (PhysicalT2BulkHistory.prescription A V).localCoefficients 1
  let u := PhysicalT2BulkHistory.state A V
  have hJ : J = ⟨fun w => v.nu w / ζ,
      fun w a => (v.slope w a - (ζ-1) * C.unitJet w a) / ζ,v.quartic / ζ^2⟩ := by
    let z := KernelChart.z (u 1).1
    have hζ' : ζ = 1+z := rfl
    have hu : (u 1).1 =
        Fin.snoc (u 0).1 (C.readAtRatio (j := 0) raw z, z) := by
      have hz := KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) (u 0)
      change z = _ at hz
      rw [hz]
      rfl
    change (⟨fun w => ((u 1).1 (Fin.last 1)).1.1 w / ζ,
      fun w a => ((u 1).1 (Fin.last 1)).1.2.1 w a / ζ,
      ((u 1).1 (Fin.last 1)).1.2.2⟩ : JetLocalCoefficients) = _
    rw [hu,Fin.snoc_last,hζ',add_sub_cancel_left]
    rfl
  have hDen : 1/2 ≤ ‖ζ‖ := by
    have h := (norm_one_add_ge : 1 - ‖ζ-1‖ ≤ ‖1 + (ζ-1)‖)
    rw [add_comm 1,sub_add_cancel] at h
    linarith
  have hJL : (J.magnitude : ℝ) ≤ l*x := by
    rw [hJ]
    apply JetLocalCoefficients.magnitude_le_of_coefficients_le _ _ (by positivity)
    · intro w
      have hF := (norm_le_pi_norm f.1 w).trans ((norm_fst_le f).trans hf)
      change ‖v.nu w‖ ≤ a*x at hF
      rw [norm_div]
      apply (div_le_iff₀ (by positivity : 0 < ‖ζ‖)).mpr
      nlinarith only [hF, mul_nonneg ha hx, mul_nonneg (mul_nonneg hL hU) hx,
        mul_le_mul_of_nonneg_left hDen (show 0 ≤ l*x by positivity), show l*x = 4*(a*x+L*x*U) by unfold l; ring]
    · intro w i
      have hF := (norm_le_pi_norm (f.2.1 w) i).trans ((norm_le_pi_norm f.2.1 w).trans
        ((norm_fst_le f.2).trans ((norm_snd_le f).trans hf)))
      have hQ : ‖(ζ-1) * C.unitJet w i‖ ≤ L*x*U := by
        rw [norm_mul]
        exact mul_le_mul hRatio (hUnit _ _) (norm_nonneg _) (by positivity)
      have hb := (norm_sub_le (v.slope w i) ((ζ-1)*C.unitJet w i)).trans (add_le_add hF hQ)
      rw [norm_div]
      apply (div_le_iff₀ (by positivity : 0 < ‖ζ‖)).mpr
      nlinarith only [hb, mul_nonneg ha hx, mul_nonneg (mul_nonneg hL hU) hx,
        mul_le_mul_of_nonneg_left hDen (show 0 ≤ l*x by positivity), show l*x = 4*(a*x+L*x*U) by unfold l; ring]
    · have hb := (norm_snd_le f.2).trans ((norm_snd_le f).trans hf)
      have hDenSq : 1/4 ≤ ‖ζ‖^2 := by
        have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2 : ℝ)) hDen 2
        linarith
      rw [norm_div,norm_pow]
      apply (div_le_iff₀ (by positivity : 0 < ‖ζ‖^2)).mpr
      calc
        _ ≤ a*x := hb
        _ ≤ (l*x)*(1/4) := by unfold l; nlinarith [mul_nonneg (mul_nonneg hL hU) hx]
        _ ≤ _ := mul_le_mul_of_nonneg_left hDenSq (by positivity)
  have ht := hTrim D.shell 0 (coefficientRgReferenceSampler_valid D 1) ρ D.shell.p N
  have hPre : N.pretrimNorm κ ρ (infraredScale D.shell 0) = N.normAt θ ρ s := by
    rw [N.pretrimNorm_eq_normAt_sqrt_two κ ρ (infraredScale D.shell 0), ← infraredScale_succ]
  erw [hPre,coefficientRgReferenceSampler_trim D N 1] at ht
  have hTrimN := ht.trans (mul_le_mul_right hN (ENNReal.ofReal M))
  have hLocal := (JetKernel.localize_normAt_le D.shell.p κ ρ s hs _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hJL (by positivity : 0 ≤ 6*ρ^2+ρ^4)))
  rw [show PhysicalT2BulkHistory.input A V 1 = _ from PhysicalT2BulkHistory.input_succ A V 0]
  refine (JetKernel.add_normAt_le _ _ κ ρ s hs.le).trans ((add_le_add hLocal hTrimN).trans ?_)
  rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold C₂
  nlinarith

end TiltedIsing.Impl.RG.Packet3
