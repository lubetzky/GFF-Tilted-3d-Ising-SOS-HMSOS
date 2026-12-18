-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.JetKernelHistoryFlowBounds
public import TiltedIsing.Impl.RG.O4ReferenceFirstShellChart
public import TiltedIsing.Impl.RG.O4ReferenceLaterShellSampledRestart
import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelCarry
import TiltedIsing.Impl.RG.JetKernelOneStepNormTransport
import Mathlib.Tactic

/-! # Initial centered remainder from the complete endpoint budget -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem o4PretrimDegreeNorm_le_degreeNorm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    K.pretrimDegreeNorm κ s n ≤ K.degreeNorm κ s n := by
  rw [K.pretrimDegreeNorm_eq_at_zero, JetKernel.degreeNorm]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.sectorNorm_eq_at κ s (n+1) a 0]
  simp only [add_zero]
  apply ENNReal.tsum_le_tsum
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem o4PretrimDegreeNorm_eq_zero_of_odd
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) (n : ℕ) (hn : ¬ Even (n+2)) :
    K.pretrimDegreeNorm κ s n = 0 := by
  rw [K.pretrimDegreeNorm_eq_at_zero]
  have h (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → ℤ × ℤ) : K.value (n+2) a x = 0 :=
    K.support (n+2) a (fun h => hn h.2.1) x
  simp only [h, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero, mul_zero]

/-- Before trimming the first sampled output, the full normalized
carry pays at most four in the dyadically shifted norm. The factor
uses the exact paired field normalization. -/
theorem o4SampledFullCarry_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    (K.normalize ζ).pretrimNorm κ ρ s ≤ 4*K.normAt κ ρ s := by
  unfold JetKernel.pretrimNorm JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : Even (n+2)
  · rw [K.normalize_pretrimDegreeNorm]
    let t := (n+2)/2
    have he : (n+2 : ℝ)/2 = (t : ℝ) := by
      have h : ((n+2 : ℕ) : ℝ)/2 = (t : ℝ) := by
        obtain ⟨j,hj⟩ := hn
        have ht : t = j := by unfold t; omega
        rw [ht,hj]
        push_cast
        ring
      simpa only [Nat.cast_add,Nat.cast_ofNat] using h
    have hi : ‖ζ⁻¹ ^ t‖ ≤ (96/95 : ℝ)^t := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (jetCarry_inverse_norm_le ζ hζ) _
    have hB : (s/2)^((n+2 : ℝ)/2-2) * ‖ζ⁻¹ ^ t‖ ≤
        4 * s^((n+2 : ℝ)/2-2) := by
      rw [he]
      calc
        _ ≤ (s/2)^((t : ℝ)-2)*(96/95 : ℝ)^t :=
          mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (by positivity) _)
        _ = (4 * (48/95 : ℝ)^t) * s^((t : ℝ)-2) := by
          simpa only [pow_zero,mul_one] using jetCarry_scale_identity s hs t 0
        _ ≤ _ := by
          have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 48/95) (by norm_num : (48/95 : ℝ) ≤ 1)
            (n := t)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs.le _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
      show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
    refine mul_le_mul' ?_ (o4PretrimDegreeNorm_le_degreeNorm K κ s hs.le n)
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc,mul_left_comm 4]
      exact mul_le_mul_of_nonneg_left hB (pow_nonneg hρ _))
  · rw [o4PretrimDegreeNorm_eq_zero_of_odd _ κ s n hn,mul_zero]
    exact bot_le

/-- At the first step the actual S5 endpoint includes the entire 
sampled action. The bound pays for its no-contraction carry, the
single-block determinant and the connected branching part before
applying the standard normalization and remainder. -/
theorem o4SampledCenteredIrrelevant_first_le_of_endpointBudget
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (K : JetFlowConstants) (Hcalc : @JetFlowCalculusBounds coefficientRgReferenceSampler K)
    (S : JetKernelTreeShellControl (o4SampledAbsorbedPairing D V 0)
      K.κ (infraredScale D.shell 0) K.c₁ K.cΓ)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : K.c₁ / K.cΓ * x ≤ 1)
    (hV : V.normAt K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x)
    (hz : |(o4SampledHistory D V 1).z| ≤ 1/96) :
    (o4SampledCenteredIrrelevant D V 1).normAt K.κ K.ρ (infraredScale D.shell 1) ≤
      ENNReal.ofReal (K.cR * ((4+4*jetKernelOneStepSelfConstant*(Real.sqrt K.cΓ/K.ρ)^2
        +2*(K.c₁/K.cΓ)*x)*x)) := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  let G := jetKernelCanonicalIntegration (fun _ => o4SampledAbsorbedPairing D V 0)
  let ζ := 1 + ((o4SampledHistory D V 1).z : ℂ)
  let s := infraredScale D.shell 0
  have hζ : ‖ζ-1‖ ≤ 1/96 := by
    simpa only [ζ,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs : 0 < s := S.scale_pos
  have hρ : 0 < K.ρ := zero_lt_one.trans_le K.rho_ge_one
  have hr : (2*‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt K.cΓ/K.ρ) ≤ 1 := by
    linarith [jetSharp_normalization_reserve ζ hζ,K.gram_reserve]
  have hA : G.OneStepEstimate 0 K.κ K.ρ s K.c₁ K.cΓ jetKernelOneStepSelfConstant (1/96 : ℝ) ζ :=
    S.oneStepEstimate K.ρ (1/96 : ℝ) ζ hρ le_rfl
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hBeta := G.betaKernel_pretrimNorm_bound_of_oneStepNormEstimate 0 K.κ K.ρ s K.c₁ K.cΓ
    jetKernelOneStepSelfConstant (1/96 : ℝ) ζ hA hζ hr hs.le hCs V x hx hV
    (div_nonneg K.c₁_pos.le K.cΓ_pos.le) hsmall
  have hsplit : (G.integration 0 V).normalize ζ = (V.normalize ζ).add (G.betaKernel 0 ζ V) := by
    apply JetKernel.ext_value
    funext n a y
    unfold JetKernelIntegration.integration JetKernelIntegration.betaKernel JetKernel.normalize JetKernel.add
    ring
  have htrim := Hcalc.trim_bound D.shell 0 (coefficientRgReferenceSampler_valid D 1)
    D.shell.p ((G.integration 0 V).normalize ζ)
  have heq : (o4SampledHistory D V 1).pretrim = G.integration 0 V := by
    simp only [o4SampledHistory, ite_true, o4SampledAbsorbedPairing, G]
  change (@JetKernel.trim (jetF54SamplingKernel D) _ ((o4SampledHistory D V 1).pretrim.normalize ζ)
    D.shell 1).normAt K.κ K.ρ (infraredScale D.shell 1) ≤ _
  rw [heq, ← coefficientRgReferenceSampler_trim D]
  refine htrim.trans ?_
  rw [hsplit]
  refine (mul_le_mul' le_rfl ((JetKernel.add_pretrimNorm_le _ _ K.κ K.ρ s hs.le).trans
    (add_le_add ((o4SampledFullCarry_pretrimNorm_le V ζ hζ K.κ K.ρ s hρ.le hs).trans
      (mul_le_mul' le_rfl hV)) hBeta))).trans_eq ?_
  have hcR : 0 ≤ K.cR := zero_le_one.trans Hcalc.cR_ge_one
  have hβ : 0 ≤ (4*jetKernelOneStepSelfConstant*(Real.sqrt K.cΓ/K.ρ)^2+2*(K.c₁/K.cΓ)*x)*x := by
    exact mul_nonneg (add_nonneg (by positivity) (by positivity [K.c₁_pos,K.cΓ_pos])) hx
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hx) hβ,
    ← ENNReal.ofReal_mul hcR]
  congr 1
  ring

end TiltedIsing.Impl.RG
