-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCurvatureSampledSuffix
public import TiltedIsing.Impl.RG.CoefficientRgCurvatureRestart
public import TiltedIsing.Impl.RG.CoefficientRgCurvatureCalculusPrefix
import TiltedIsing.Impl.RG.JetKernelPropositionTwoCanonical
public import TiltedIsing.Impl.RG.JetKernelMemoryConstant
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # The nonterminal curvature derivative on the actual sampled readout -/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology ENNReal

/-- Moving the dyadic origin preserves the adaptation and shrinks its
outer-support margins. This supplies the physical representative used by
the single indexed sampler. -/
@[expose] noncomputable def coefficientRgCurvatureShiftAdapted
    (D : AdaptedInfraredCutoffData) (a : ℕ) : AdaptedInfraredCutoffData :=
  { D with
    shell := jetPropagatorMarkShiftShell D.shell a
    adapted_chart_margin := by
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell a) (by norm_num))
        (norm_nonneg _)).trans_lt D.adapted_chart_margin
    adapted_separation_margin := by
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell a) (by norm_num))
        (norm_nonneg _)).trans_lt D.adapted_separation_margin }

private theorem curvature_valid_shift
    (D : AdaptedInfraredCutoffData) (a i : ℕ) :
    coefficientRgReferenceSampler.Valid (jetPropagatorMarkShiftShell D.shell a) i :=
  coefficientRgReferenceSampler_valid (coefficientRgCurvatureShiftAdapted D a) i

private theorem curvature_shiftedTrim
    (D : AdaptedInfraredCutoffData) (a i : ℕ) (K : JetKernel D.shell.p) :
    let E := jetPropagatorMarkShiftShell D.shell a
    @JetKernel.trim coefficientRgReferenceSampler _ K E i =
      @JetKernel.trim (jetF54SamplingKernel D) _ K E i :=
  coefficientRgReferenceSampler_trim (coefficientRgCurvatureShiftAdapted D a) K i

private theorem curvature_shiftedFlow
    (D : AdaptedInfraredCutoffData) (a : ℕ) (G : JetKernelIntegration D.shell.p)
    (H : JetKernelPrescribedHistory) (I : JetKernel D.shell.p) (n : ℕ) :
    let E := jetPropagatorMarkShiftShell D.shell a
    @jetFlowFromWithSampling coefficientRgReferenceSampler _ G E H I n =
      @jetFlowFromWithSampling (jetF54SamplingKernel D) _ G E H I n := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jetFlowFromWithSampling, ih, curvature_shiftedTrim D a (n + 1)]

private theorem curvature_shiftedBeta
    (D : AdaptedInfraredCutoffData) (a : ℕ) (G : JetKernelIntegration D.shell.p)
    (H : JetKernelPrescribedHistory) (I : JetKernel D.shell.p) (n : ℕ) :
    let E := jetPropagatorMarkShiftShell D.shell a
    @jetFlowBetaFromWithSampling coefficientRgReferenceSampler _ G E H I n =
      @jetFlowBetaFromWithSampling (jetF54SamplingKernel D) _ G E H I n := by
  dsimp only [jetFlowBetaFromWithSampling]
  rw [curvature_shiftedFlow D a G H I n]

/-- At any admitted common-history input, the independently initialized
signed trajectory and the terminal contraction are finite in the exact
calculus norms. -/
theorem coefficientRgSampledSuffix_finite_of_calculusBounds
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (g : ℕ → JetKernelOneStepPairingData p) (E : InfraredShellData)
    (H : JetKernelPrescribedHistory) (n : ℕ)
    (S : ∀ i ≤ n, JetKernelTreeShellControl (g i) C.κ (infraredScale E i) C.c₁ C.cΓ)
    (hd : ∀ i ≤ n, JetSamplingKernel.Valid E (i + 1))
    (ht : ∀ i ≤ n, ∀ K : JetKernel p,
      (K.trim E (i + 1)).normAt C.κ C.ρ (infraredScale E (i + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale E i))
    (hl : ∀ i ≤ n, ((H.localCoefficients i).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ i ≤ n, ‖H.normalization i - 1‖ ≤ C.ε₀)
    (I : JetKernelTreeFlowSpace p C E 0) (hI : ‖I‖ ≤ 3 * C.cS * C.ε₀) :
    let R := jetKernelCanonicalIntegration g
    let J := jetFlowFromWithSampling R E H I.val n
    let L := JetKernel.localize p (infraredScale E n) (H.localCoefficients n)
    J.FiniteAt C.κ C.ρ (infraredScale E n) ∧
      (R.betaKernel n (H.normalization n) (L.add J)).FiniteAt C.κ C.ρ (infraredScale E (n + 1)) := by
  intro R J L
  obtain ⟨hinput, hmodel⟩ := jetKernelFiniteHistoryMap_admissible_point C bounds g E H n S hd ht I hI hl hζ
  have hJ : J.FiniteAt C.κ C.ρ (infraredScale E n) := by
    unfold J R
    rw [← (hmodel n (Nat.le_succ _)).1]
    exact (jetKernelFiniteHistoryMap C g E H n S hd ht n (Nat.le_succ _) (I, 0)).property.2
  refine ⟨hJ, ?_⟩
  have hs : 0 < infraredScale E n := div_pos E.dStar.property (by positivity)
  have hsmall := (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le
  have hR : 0 ≤ C.inputRadius := by
    simpa only [zero_add, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using jetFlowConstants_input_norm_radius C 0 0 le_rfl C.epsilon_pos.le le_rfl
        (by rw [mul_zero]) 0
  rw [infraredScale_succ]
  exact coefficientRgCurvatureBeta_finiteAt C g n (infraredScale E n) hs _
    ((hζ n le_rfl).trans (C.epsilon_le.trans (min_le_left _ _))) (L.add J) hR (S n le_rfl)
    (hinput n le_rfl) hsmall

set_option backward.isDefEq.respectTransparency false in
/-- The canonical sampled estimate, applied at the actual analytic
restart path, controls the full nonterminal normalized readout. The
analytic path must agree with the marked trimmed output on a disc, and
the uniform restart size is tested in the same chart
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgCurvatureReadout_hasDerivWithinAt_of_restart
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ)
    (hl : ∀ i, ‖l i‖ ≤ C.ε₀) (hz : ∀ i, ‖z i‖ ≤ C.ε₀)
    (hS : ∀ i, JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let a := k + 1
    let j := a + n
    let H := criticalComplexCurvatureHistory l z j
    let r i := sourceRGShellPairing D (criticalComplexShells D z true i)
    let f i := sourceRGShellPairing D (criticalComplexShells D z false i)
    let V := (jetKernelCanonicalIntegration f).flowInput D.shell H (JetKernel.zero D.shell.p) k
    let Q := jetPropagatorMarkSuffixQ C D.shell a
    ∀ (P : ℂ → JetKernelTreeFiniteSpace D.shell.p Q)
      (_he : ∀ u, ‖u‖ ≤ d⁻¹ → (P u).val =
        (((jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex (r k) (f k) u)).integration
          k V).normalize (H.normalization k)).trim D.shell a)
      (_hP : ∀ u, ‖u‖ ≤ d⁻¹ → ‖P u‖ ≤ 3 * C.cS * C.ε₀)
      (t : ℝ) (_ht : t ∈ Set.Icc 0 1) (v : JetKernelTreeFiniteSpace D.shell.p Q),
      HasDerivAt P v (t : ℂ) →
      ∃ w : JetFlowLocalVector,
        HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l z j k (u : ℂ))
          w (Set.Icc 0 1) t ∧
        ‖w‖ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * ‖v‖ := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  intro a j H r f V Q P he hP t ht v hv
  let E := jetPropagatorMarkShiftShell D.shell a
  let H' := jetPropagatorMarkShiftHistory (criticalComplexCurvatureHistory l z (j + 1)) a
  let g i := r (a + i)
  have hEₛ (i : ℕ) : infraredScale E i = infraredScale D.shell (a + i) :=
    jetPropagatorMarkShiftShell_scale D.shell a i
  have hS' i (_ : i ≤ n) : JetKernelTreeShellControl (g i) C.κ (infraredScale E i) C.c₁ C.cΓ := by
    rw [hEₛ]
    exact hS _
  have hD i (_ : i ≤ n) : JetSamplingKernel.Valid E (i + 1) := curvature_valid_shift D a (i + 1)
  have hT i (hi : i ≤ n) (K : JetKernel D.shell.p) :=
    bounds.trim_bound E i (hD i hi) D.shell.p K
  have hL i (_ : i ≤ n) : ((H'.localCoefficients i).magnitude : ℝ) ≤ C.ε₀ := by
    change ((criticalComplexCurvatureHistory l z (j + 1)).localCoefficients (a + i)).magnitude.val ≤ _
    rw [criticalComplexCurvatureHistory_magnitude]
    exact hl _
  have hZ i (hi : i ≤ n) : ‖H'.normalization i - 1‖ ≤ C.ε₀ := by
    change ‖(if a + i < j + 1 then 1 + z (a + i + 1) else 1) - 1‖ ≤ _
    rw [ite_eq_left (Nat.lt_succ_of_le (Nat.add_le_add_left hi a)), add_sub_cancel_left]
    exact hz _
  have hread (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (infraredScale E n / 2)) :=
    bounds.readout_bound D.shell.p K _ (half_pos (div_pos E.dStar.property (by positivity))) hK
  have hnear : ∀ᶠ u : ℂ in 𝓝 (t : ℂ), ‖u‖ ≤ d⁻¹ := by
    have ht' : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    have hrad : 1 < d⁻¹ := by rw [lt_inv_comm₀ one_pos hd, inv_one]; linarith
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (ht'.trans_lt hrad))] with u hu
    exact (mem_ball_zero_iff.mp hu).le
  obtain ⟨_, hβ, hβδ, hself, hsecond⟩ := jetFlowConstants_calculusMemoryConstant_bounds C
  have hI : ‖P (t : ℂ)‖ ≤ 3 * C.cS * C.ε₀ := hP _ hnear.self_of_nhds
  have hp := jetFlow_propositionTwo_canonical_of_initial_bound C bounds g E H' n hS' hD hT hread
    C.calculusMemoryConstant hβ hβδ hself hsecond (P (t : ℂ)).val (P (t : ℂ))
    ((P (t : ℂ)).property.1.trim_eq E 0).symm C.ε₀ C.epsilon_pos.le le_rfl hI hL hZ
  obtain ⟨w, hw, hwb⟩ := coefficientRgSampledSuffixBeta_hasDerivAt_of_proposition2
    C C.calculusMemoryConstant g E H' n C.ε₀ P v (t : ℂ) hv hp
  have hwf : HasDerivAt (fun u => jetFlowLocalEncode
      (@jetFlowBetaFromWithSampling (jetF54SamplingKernel D) _ (jetKernelCanonicalIntegration g)
        E H' (P u).val n)) w (t : ℂ) := by
    have hf (u : ℂ) := curvature_shiftedBeta D a (jetKernelCanonicalIntegration g) H' (P u).val n
    exact hw.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u =>
      congrArg jetFlowLocalEncode (hf u).symm))
  let L := JetKernel.localize D.shell.p (infraredScale E n) (H'.localCoefficients n)
  let carry := jetFlowLocalEncode ((L.normalize (1 + z (j + 1))).localReadout (infraredScale E (n + 1)))
  have hζ : ‖1 + z (j + 1) - 1‖ ≤ 1 / 96 := by
    rw [add_sub_cancel_left]
    exact (hz _).trans (C.epsilon_le.trans (min_le_left _ _))
  have hn : H'.normalization n = 1 + z (j + 1) := by
    change (if j < j + 1 then 1 + z (j + 1) else 1) = _
    rw [ite_eq_left (Nat.lt_succ_self _)]
  have heq : (fun u : ℂ => criticalComplexCurvaturePath D l z j k u) =ᶠ[𝓝 (t : ℂ)]
      (fun u => carry + jetFlowLocalEncode
        (@jetFlowBetaFromWithSampling (jetF54SamplingKernel D) _ (jetKernelCanonicalIntegration g)
          E H' (P u).val n)) := by
    filter_upwards [hnear] with u hu
    obtain ⟨hJ, hβf⟩ := coefficientRgSampledSuffix_finite_of_calculusBounds C bounds g E H' n hS' hD hT hL hZ (P u) (hP u hu)
    rw [hn] at hβf
    have hshift := curvature_shiftedFlow D a (jetKernelCanonicalIntegration g) H' (P u).val n
    change (@jetFlowFromWithSampling coefficientRgReferenceSampler _ (jetKernelCanonicalIntegration g)
      E H' (P u).val n) = _ at hshift
    rw [hshift] at hJ hβf
    rw [he u hu] at hJ hβf ⊢
    exact coefficientRgCurvaturePath_eq_sampledSuffixBeta_of_finiteAt D l z k n u
      C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) hζ hJ hβf
  have hw' := (hwf.const_add carry).congr_of_eventuallyEq heq
  refine ⟨w, ?_, hwb⟩
  apply HasDerivAt.hasDerivWithinAt
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] using
    hw'.scomp t Complex.ofRealCLM.hasDerivAt

end TiltedIsing.Impl.RG
