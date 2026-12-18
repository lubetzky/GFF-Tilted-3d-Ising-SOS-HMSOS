-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointBetaDerivative
public import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # Terminal beta derivative in a quadratic endpoint direction -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter
open scoped Topology

private theorem localize_quadratic_value_eq_zero {p : Fin 2 → ℝ × ℝ}
    (s : ℝ) (l : JetLocalCoefficients) (hl : l.quartic = 0)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.localize p s l).value n a x = 0 := by
  change ((∑ w : Fin 2, (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).value n a x) +
      ∑ wa : Fin 2 × Fin 2, (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
        (Complex.I * l.slope wa.1 wa.2)).value n a x) +
    (jetLocalQuartic p l.quartic).value n a x = 0
  have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p w m c).value n a x = 0 := by
    by_contra h
    exact hn (JetKernel.onsite_nonzero_word p 2 _ _ _ _ _ c n a x h).choose
  simp only [hq, Finset.sum_const_zero, add_zero, zero_add, hl]
  unfold jetLocalQuartic JetKernel.onsite
  dsimp only
  split <;> simp

/-- A contracted quadratic endpoint alone has no positive-degree output.
This identity holds before trimming and for the signed canonical
contraction (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgCanonicalSelfPart_localize_eq_zero_of_quadratic
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (j : ℕ) (s : ℝ) (l : JetLocalCoefficients) (hl : l.quartic = 0) :
    (jetKernelCanonicalIntegration g).selfPart j (JetKernel.localize p s l) = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  change (∑' z : JetKernelOneStepCanonicalSelfIndex,
    (JetKernel.oneStepCanonicalSelf (g j) z (JetKernel.localize p s l)).value n a x) = 0
  have hzero (z : JetKernelOneStepCanonicalSelfIndex) :
      (JetKernel.oneStepCanonicalSelf (g j) z (JetKernel.localize p s l)).value n a x = 0 := by
    let d := z.datum
    by_cases h : n = d.external
    · subst n
      change (JetKernel.oneStepColorContraction (g j) 1 d (fun _ => JetKernel.localize p s l)).value
        d.external a x = 0
      rw [JetKernel.oneStepColorContraction_value]
      have hd : (d.family.words 0).length ≠ 2 := by
        have ht := d.total_degree
        have hp : 0 < d.pairs := z.pairs_pos
        have he : 2 ≤ d.external := d.nonconstant
        simp only [Fin.sum_univ_one] at ht
        rw [d.length]
        omega
      have hmask α y :
          jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.localize p s l) 0 α y = 0 := by
        simp [jetKernelOneStepMaskedInput, localize_quadratic_value_eq_zero s l hl hd]
      simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
        jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, jetKernelOneStepInputProduct, hmask]
    · exact jetCanonicalSelf_value_eq_zero_of_ne (g j) z _ n a x h
  simp only [hzero, tsum_zero]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (CL : ℝ) (hCL : 0 ≤ CL)
  (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ (Q.s / 2) →
    ENNReal.ofReal ((K.localReadout (Q.s / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ (Q.s / 2))

set_option backward.isDefEq.respectTransparency false in
/-- The actual terminal beta derivative has only the branching contribution
in a quadratic endpoint direction with fixed normalization. The readout
retains its field units (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernelTreeShellControl.jointHistoryBeta_fderiv_quadratic_norm_le
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ < 1)
    (M : JetFlowLocalVector) (hM : M.2.2 = 0) :
    ‖fderiv ℂ (S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ)
      ((I, l), η) ((0, M), 0)‖ ≤
        CL * Q.ρ⁻¹ ^ 2 * (4 * (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖) *
          ‖jetKernelLocalInput p Q M‖ := by
  let A := jetKernelFlowInputChart p Q
  let F := S.jointHistoryBeta Q hκ hreserve CL hCL hbound ζ
  let f := fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector => F (y, η)
  let b := fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector =>
    S.betaReadoutMap Q hκ (1 / 96) (ζ + η) (by norm_num) hζ.le hr CL hCL hbound (A y)
  have hc : ContinuousAt (fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector =>
      (c₁ / cΓ) * ‖A y‖) (I, l) := by fun_prop
  have he : f =ᶠ[𝓝 (I, l)] b := by
    filter_upwards [hc.eventually_lt_const hsmall] with y hy
    exact S.jointBetaReadoutMap_eq_fixed Q hκ hreserve CL hCL hbound (ζ + η) hζ.le hr (A y) hy.le
  let B := S.branchingUntrimmedCoefficients Q hκ.le (1 / 96) (ζ + η) (by norm_num) hζ.le hr
  let U := S.selfUntrimmedLinear Q hκ.le (1 / 96) (ζ + η) (by norm_num) hζ.le hr
  let T := jetKernelReadoutContinuous p (jetKernelHalfNormParameters Q) hκ CL hCL hbound
  obtain ⟨hL, hb⟩ := jetKernelOneStep_hasFDerivAt_series_of_operatorBounds B
    (c₁ / cΓ) (div_pos S.line_pos S.gram_pos)
    (S.branchingUntrimmedCoefficients_norm_le Q hκ.le (1 / 96) (ζ + η) (by norm_num) hζ.le hr)
    (A (I, l)) hsmall.le
  have hD := T.hasFDerivAt.comp (A (I, l)) (U.hasFDerivAt.add hL)
  have hf := (hD.comp (I, l) A.hasFDerivAt).congr_of_eventuallyEq he
  have hV : ‖A (I, l)‖ < (c₁ / cΓ)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ (div_pos S.line_pos S.gram_pos)).mpr (by nlinarith only [hsmall])
  have hz : ζ + η ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  have hfull := (S.jointHistoryBeta_analyticAt Q hκ hreserve CL hCL hbound ζ I l η hz hV).differentiableAt.hasFDerivAt
  let J : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) →L[ℂ]
      (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) × ℂ := (ContinuousLinearMap.id ℂ _).prod 0
  have hin : HasFDerivAt (fun y : JetKernelTreeFiniteSpace p Q × JetFlowLocalVector => (y, η)) J (I, l) :=
    (hasFDerivAt_id (I, l)).prodMk (hasFDerivAt_const η (I, l))
  change HasFDerivAt F (fderiv ℂ F ((I, l), η)) ((I, l), η) at hfull
  have hcomp := hfull.comp (I, l) hin
  change HasFDerivAt f ((fderiv ℂ F ((I, l), η)).comp J) (I, l) at hcomp
  have hd := congrArg (fun L : (JetKernelTreeFiniteSpace p Q × JetFlowLocalVector) →L[ℂ]
    JetFlowLocalVector => L (0, M)) (hcomp.unique hf)
  have ha : A (0, M) = jetKernelLocalInput p Q M := by
    simp [A, jetKernelFlowInputChart]
  have hu : U (jetKernelLocalInput p Q M) = 0 := by
    apply Subtype.ext
    rw [S.selfUntrimmedLinear_kernel Q hκ.le (1 / 96) (ζ + η) (by norm_num) hζ.le hr,
      show (jetKernelLocalInput p Q M).val = JetKernel.localize p Q.s (jetFlowLocalDecode M) from rfl,
      coefficientRgCanonicalSelfPart_localize_eq_zero_of_quadratic _ _ _ _
        (show (jetFlowLocalDecode M).quartic = 0 from hM)]
    apply JetKernel.ext_value
    funext n a x
    exact mul_zero _
  simp only [ContinuousLinearMap.comp_apply, add_apply, ha, hu, zero_add] at hd
  rw [show fderiv ℂ F ((I, l), η) ((0, M), 0) = _ from hd]
  calc
    _ ≤ ‖T‖ * _ := T.le_opNorm _
    _ ≤ (CL * Q.ρ⁻¹ ^ 2) * ((4 * (c₁ / cΓ) * ‖A (I, l)‖) * ‖jetKernelLocalInput p Q M‖) := by
      apply mul_le_mul
      · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        exact jetKernelReadoutLinear_bound p (jetKernelHalfNormParameters Q) hκ CL hbound hCL
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

end TiltedIsing.Impl.RG
