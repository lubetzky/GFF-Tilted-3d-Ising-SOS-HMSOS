-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksBetaAnalytic
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Terminal curvature mark on the normalized sampled output -/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped ENNReal Topology

/-- At the terminal shell, curvature differentiates only the contracted
part of the normalized output. A signed shell difference of size `d`
therefore costs `2 * d` times the common one-shell bound on the entering
kernel. Both the full input and the terminal field ratio are retained
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgCurvaturePath_terminalDerivative_of_inputBound
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
        {ρ c₁ Γ d x : ℝ}, 1 ≤ ρ → 0 < d → d ≤ 1 / 2 → 0 ≤ x →
        let g₀ := criticalComplexShells D z true j
        let g := criticalComplexShells D z false j
        let ζ := 1 + z (j + 1)
        let s := infraredScale D.shell j
        SourceRGShellBounds D j κ c₁ Γ g₀ →
        SourceRGShellBounds D j κ (d * c₁) (d * Γ) (fun w q => g w q - g₀ w q) →
        ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * Γ) / ρ) ≤ 1 →
        (c₁ / Γ) * x ≤ 1 →
        (letI : JetSamplingKernel := jetF54SamplingKernel D
         ((jetKernelCanonicalIntegration (fun i => sourceRGShellPairing D (criticalComplexShells D z false i))).flowInput
            D.shell (criticalComplexCurvatureHistory l z j) (JetKernel.zero D.shell.p) j).normAt
              κ ρ s ≤ ENNReal.ofReal x) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ v : JetFlowLocalVector,
          HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l z j j (u : ℂ))
            v (Set.Icc 0 1) t ∧
          ‖v‖ ≤ 2 * d * (CL * ρ⁻¹ ^ 2 *
            (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * Γ) / ρ) ^ 2 * x + 2 * (c₁ / Γ) * x ^ 2)) := by
  obtain ⟨CL, hCL, hread⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro D l z j ρ c₁ Γ d x hρ hd hdhalf hx g₀ g ζ s h₀ hΔ hζ hreserve hsmall hV t ht
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let R := sourceRGShellPairing D g₀
  let δg := sourceRGShellPairing D (fun w q => g w q - g₀ w q)
  let full i := sourceRGShellPairing D (criticalComplexShells D z false i)
  let ref i := sourceRGShellPairing D (criticalComplexShells D z true i)
  let H := criticalComplexCurvatureHistory l z j
  let Z := JetKernel.zero D.shell.p
  let V := (jetKernelCanonicalIntegration full).flowInput D.shell H Z j
  let b u := R.perturb δg u
  have hspos : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ, s / 2, zero_lt_one.trans_le hρ, half_pos hspos⟩
  have hs : 2 * Q.s = s := by change 2 * (s / 2) = s; ring
  have hout : infraredScale D.shell (j + 1) = Q.s := infraredScale_succ _ _
  have hζ₀ : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hζ
    norm_num at hζ
  obtain ⟨S₀⟩ := h₀.1.2
  obtain ⟨T₀⟩ := hΔ.1.2
  have S : JetKernelTreeShellControl R Q.κ (2 * Q.s) c₁ Γ := hs.symm ▸ S₀
  have T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * c₁) (d * Γ) := hs.symm ▸ T₀
  have hV' : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x := hs.symm ▸ hV
  have hsmall' : ((2 * c₁) / (2 * Γ)) * x ≤ 1 := by
    rw [show (2 * c₁) / (2 * Γ) = c₁ / Γ by ring]
    exact hsmall
  obtain ⟨F, hF, hFe, hFn, _⟩ := jetPropagatorMark_oneStep_full_analytic Q hκ R δg
    c₁ Γ d (1 / 96) x ζ S T hd hx hζ₀ le_rfl hζ hreserve V hV' hsmall'
  obtain ⟨_, L, _, hL, _⟩ := jetPropagatorMark_readout_clm (p := D.shell.p) Q hκ hρ
  let carry : JetKernelTreeFullSpace D.shell.p Q := ⟨V.normalize ζ,
    (V.rawCarry_normAt_halve_le hκ.le (zero_le_one.trans hρ) hspos ζ hζ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hV.trans_lt ENNReal.ofReal_lt_top))⟩
  have hpair : full j = R.perturb δg 1 := sourceRGShellPairing_eq_curvaturePencil_of_bounds g g₀ h₀ hΔ
  have hpencil (u : ℂ) : jetPropagatorMarkConvex (ref j) (full j) u = b u := by
    change jetPropagatorMarkConvex R (full j) u = _
    apply jetPropagatorMark_pairing_ext
    funext a a'
    rw [jetPropagatorMarkConvex_value, hpair]
    simp only [b, JetKernelOneStepPairingData.perturb, one_mul]
    ring
  have heq (u : ℂ) (hu : ‖u‖ ≤ d⁻¹) : criticalComplexCurvaturePath D l z j j u = L carry + L (F u) := by
    let a i := if i < j then full i else if i = j then jetPropagatorMarkConvex (ref i) (full i) u else ref i
    let A := jetKernelCanonicalIntegration a
    have hI := canonicalIrrelevantFlow_congr_prefix D.shell Z j (g := a) (g' := full)
      (H := H) (H' := H) (fun i hi => ite_eq_left hi) (fun _ _ => rfl) (fun _ _ => rfl)
    have hVa : A.flowInput D.shell H Z j = V := by
      simp only [JetKernelIntegration.flowInput, V, A, hI]
    change jetFlowLocalEncode (((A.integration j (A.flowInput D.shell H Z j)).normalize ζ).localReadout
      (infraredScale D.shell (j + 1))) = _
    rw [hVa, hout, ← map_add, hL]
    congr 2
    rw [show (carry + F u).val = (V.normalize ζ).add (F u).val from rfl, hFe u hu]
    have ha : a j = b u := by simpa [a] using hpencil u
    rw [canonicalIntegration_congr_step j (g := a) (g' := fun _ => b u) ha]
    apply JetKernel.ext_value
    funext n labels sites
    simp only [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernelIntegration.selfPart,
      JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, b, JetKernel.normalize, JetKernel.add,
      mul_add, add_assoc]
  let M := CL * ρ⁻¹ ^ 2 *
    (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * Γ) / ρ) ^ 2 * x + 2 * (c₁ / Γ) * x ^ 2)
  have hnorm (u : ℂ) (hu : ‖u‖ ≤ d⁻¹) : ‖L (F u)‖ ≤ M := by
    have hh := (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le ((F u).val.localReadout Q.s))).trans
      (hread _ (F u).val ρ Q.s hρ Q.scale_pos (F u).property)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F u).property.ne) hh
    have hLu : ‖L (F u)‖ ≤ CL * ρ⁻¹ ^ 2 * ‖F u‖ := by
      change ‖L (F u)‖ ≤ CL * ρ⁻¹ ^ 2 * ((F u).val.normAt κ ρ Q.s).toReal
      simpa only [hL, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ CL * ρ⁻¹ ^ 2)] using hreal
    have hb := hFn u hu
    rw [show (2 * c₁) / (2 * Γ) = c₁ / Γ by ring] at hb
    exact hLu.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  let f := fun u : ℂ => L (F ((t : ℂ) + u))
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hrad : 1 + (2 * d)⁻¹ ≤ d⁻¹ := by
    rw [← one_div (2 * d), ← one_div d]
    apply (le_div_iff₀ hd).mpr
    rw [add_mul, one_mul, show (1 / (2 * d)) * d = (1 / 2 : ℝ) by field_simp]
    linarith
  have hshift (u : ℂ) (hu : ‖u‖ ≤ (2 * d)⁻¹) : ‖(t : ℂ) + u‖ ≤ d⁻¹ :=
    (norm_add_le _ _).trans ((add_le_add ht' hu).trans hrad)
  have hf : DiffContOnCl ℂ f (ball 0 (2 * d)⁻¹) := by
    have hmap : Set.MapsTo (fun u : ℂ => (t : ℂ) + u) (ball 0 (2 * d)⁻¹) (ball 0 d⁻¹) := by
      intro u hu
      rw [mem_ball_zero_iff] at hu ⊢
      exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ht' hu).trans_le hrad)
    have hline : Differentiable ℂ (fun u : ℂ => (t : ℂ) + u) := by fun_prop
    have hcont : DiffContOnCl ℂ (fun u : ℂ => (t : ℂ) + u) (ball 0 (2 * d)⁻¹) :=
      hline.diffContOnCl
    exact (L.differentiable.comp_diffContOnCl hF).comp hcont hmap
  have hb := jetPropagatorMark_cauchy_of_bound f (2 * d) M (by positivity) hf (fun u hu =>
    hnorm ((t : ℂ) + u) (hshift u (by simpa only [mem_closedBall_zero_iff] using sphere_subset_closedBall hu)))
  have hzt : (t : ℂ) ∈ ball 0 d⁻¹ := by
    rw [mem_ball_zero_iff]
    exact ht'.trans_lt (lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity : 0 < (2 * d)⁻¹)) hrad)
  have hFa := (L.differentiable.comp_diffContOnCl hF).differentiableOn.differentiableAt
    (isOpen_ball.mem_nhds hzt)
  let v := deriv (fun u : ℂ => L (F u)) (t : ℂ)
  have hv : HasDerivAt (fun u : ℂ => L (F u)) v (t : ℂ) := hFa.hasDerivAt
  have hshifted : HasDerivAt f v 0 := HasDerivAt.comp_const_add (t : ℂ) 0 (by simpa only [add_zero] using hv)
  rw [hshifted.deriv] at hb
  refine ⟨v, ?_, hb⟩
  apply HasDerivAt.hasDerivWithinAt
  have hvReal : HasDerivAt (fun u : ℝ => L carry + L (F (u : ℂ))) v t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] using
      (hv.const_add (L carry)).scomp t Complex.ofRealCLM.hasDerivAt
  apply hvReal.congr_of_eventuallyEq
  have hnear : Complex.ofReal ⁻¹' ball (0 : ℂ) d⁻¹ ∈ 𝓝 t :=
    (isOpen_ball.preimage Complex.continuous_ofReal).mem_nhds hzt
  filter_upwards [hnear] with u hu
  exact heq (u : ℂ) (mem_ball_zero_iff.mp hu).le

end TiltedIsing.Impl.RG
