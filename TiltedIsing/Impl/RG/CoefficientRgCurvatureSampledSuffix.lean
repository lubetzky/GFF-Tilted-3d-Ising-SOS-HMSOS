-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksF54Shift
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSuffixPropagation
import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-! # Sampled suffix with the terminal field ratio installed -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology

private theorem sampledSuffix_eq_shiftedFlow
    (D : AdaptedInfraredCutoffData) (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (H H' : JetKernelPrescribedHistory) (I : JetKernel D.shell.p) (k n : ℕ)
    (hL : ∀ i < n, H.localCoefficients (k + i) = H'.localCoefficients (k + i))
    (hZ : ∀ i < n, H.normalization (k + i) = H'.normalization (k + i)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    jetFlowSampledSuffix (jetKernelCanonicalIntegration g) D.shell H k I n =
      jetFlowFromWithSampling (jetKernelCanonicalIntegration (fun i => g (k + i)))
        (jetPropagatorMarkShiftShell D.shell k) (jetPropagatorMarkShiftHistory H' k) I n := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht (K : JetKernel D.shell.p) :
        K.trim (jetPropagatorMarkShiftShell D.shell k) (n + 1) = K.trim D.shell (k + (n + 1)) :=
      jetPropagatorMarkShiftShell_trim_of_kernel K D.shell k (n + 1)
        (jetF54SamplingKernel_shift D D.shell k (n + 1))
    simp only [jetFlowSampledSuffix, jetFlowFromWithSampling, jetPropagatorMarkShiftShell_scale,
      jetPropagatorMarkShiftHistory, jetPropagatorMarkShift_integration, ht, ← Nat.add_assoc]
    rw [hL n (Nat.lt_succ_self _), hZ n (Nat.lt_succ_self _), ih
      (fun i hi => hL i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hZ i (hi.trans (Nat.lt_succ_self _)))]
    rfl

/-- At a nonterminal mark, the curvature path is the actual sampled
beta on the restarted reference suffix plus its prescribed local
carry. The suffix begins from the marked trimmed output unchanged,
and its terminal step includes the common field ratio. Finiteness of
the incoming irrelevant part and contracted part justifies additivity
of the symbol readout (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgCurvaturePath_eq_sampledSuffixBeta_of_finiteAt
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (t : ℂ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let a := k + 1
    let j := a + n
    let H := criticalComplexCurvatureHistory l z j
    let r i := sourceRGShellPairing D (criticalComplexShells D z true i)
    let f i := sourceRGShellPairing D (criticalComplexShells D z false i)
    let R := jetKernelCanonicalIntegration (fun i => r (a + i))
    let E := jetPropagatorMarkShiftShell D.shell a
    let P := jetPropagatorMarkShiftHistory (criticalComplexCurvatureHistory l z (j + 1)) a
    let M := jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex (r k) (f k) t)
    let V := (jetKernelCanonicalIntegration f).flowInput D.shell H (JetKernel.zero D.shell.p) k
    let I := ((M.integration k V).normalize (H.normalization k)).trim D.shell a
    let J := jetFlowFromWithSampling R E P I n
    let L := JetKernel.localize D.shell.p (infraredScale E n) (P.localCoefficients n)
    let ζ := 1 + z (j + 1)
    ‖ζ - 1‖ ≤ 1 / 96 → J.FiniteAt κ ρ (infraredScale E n) →
    (R.betaKernel n ζ (L.add J)).FiniteAt κ ρ (infraredScale E (n + 1)) →
    criticalComplexCurvaturePath D l z j k t =
      jetFlowLocalEncode (((L.normalize ζ).localReadout (infraredScale E (n + 1)))) +
        jetFlowLocalEncode (jetFlowBetaFromWithSampling R E P I n) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro a j H r f R E P M V I J L ζ hζ hJ hbeta
  let R₀ := jetKernelCanonicalIntegration r
  have hshift : jetFlowSampledSuffix R₀ D.shell H a I n = J := by
    apply sampledSuffix_eq_shiftedFlow
    · intro i _
      rfl
    · intro i hi
      have hi' : a + i < j := Nat.add_lt_add_left hi _
      have hi'' : a + i < j + 1 := Nat.lt_succ_of_lt hi'
      change (if a + i < j then 1 + z (a + i + 1) else 1) =
        (if a + i < j + 1 then 1 + z (a + i + 1) else 1)
      rw [ite_eq_left hi', ite_eq_left hi'']
  have hnorm : P.normalization n = ζ := by
    change (if j < j + 1 then 1 + z (j + 1) else 1) = ζ
    rw [ite_eq_left (Nat.lt_succ_self _)]
  have hscale : infraredScale E (n + 1) = infraredScale D.shell (j + 1) := by
    rw [jetPropagatorMarkShiftShell_scale, Nat.add_succ]
  have hL : L = JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j) := by
    unfold L
    rw [jetPropagatorMarkShiftShell_scale]
    rfl
  have hpath : criticalComplexCurvaturePath D l z j k t =
      jetFlowLocalEncode (((R.integration n (L.add J)).normalize ζ).localReadout (infraredScale E (n + 1))) := by
    rw [criticalComplexCurvaturePath_eq_referenceSuffix D l z k n t]
    change jetFlowLocalEncode (((R₀.integration j
      ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add
        (jetFlowSampledSuffix R₀ D.shell H a I n))).normalize ζ).localReadout (infraredScale D.shell (j + 1))) = _
    rw [hshift, ← hL, hscale, jetPropagatorMarkShift_integration]
  have hβ : jetFlowBetaFromWithSampling R E P I n =
      (R.betaKernel n ζ (L.add J)).localReadout (infraredScale E (n + 1)) := by
    change (((R.integration n (L.add J)).normalize (P.normalization n)).add
      (((L.add J).normalize (P.normalization n)).smul (-1))).localReadout _ = _
    rw [hnorm, R.integration_sub_input]
  have hIr : J.IsIrrelevant := by
    cases n with
    | zero => exact JetKernel.trim_isIrrelevant _ _ _
    | succ n => exact JetKernel.trim_isIrrelevant _ _ _
  have hs : 0 < infraredScale E n := div_pos E.dStar.property (by positivity)
  have hs' : 0 < infraredScale E (n + 1) := div_pos E.dStar.property (by positivity)
  have hcarry (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ (infraredScale E n)) :
      (K.normalize ζ).FiniteAt κ ρ (infraredScale E (n + 1)) := by
    rw [infraredScale_succ]
    exact (K.rawCarry_normAt_halve_le hκ.le hρ.le hs ζ hζ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK)
  have hLF : L.FiniteAt κ ρ (infraredScale E n) := JetKernel.localize_finiteAt _ _ _ _ _
  have hnormAdd : ((R.integration n (L.add J)).normalize ζ) =
      ((L.normalize ζ).add (J.normalize ζ)).add (R.betaKernel n ζ (L.add J)) := by
    apply JetKernel.ext_value
    funext m labels sites
    simp only [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernel.normalize,
      JetKernel.add, mul_add, add_assoc]
  rw [hpath, hβ, hnormAdd,
    jetPropagatorMark_readout_add _ _ κ ρ _ _ hκ hρ hs' ((hcarry _ hLF).add (hcarry _ hJ) hs'.le) hbeta,
    jetPropagatorMark_readout_add _ _ κ ρ _ _ hκ hρ hs' (hcarry _ hLF) (hcarry _ hJ),
    (hIr.normalize ζ).localReadout_eq_zero (hcarry _ hJ) hκ hρ hs' (infraredScale E (n + 1))]
  simp [jetFlowLocalEncode]

/-- Short memory on the sampled carrier propagates the derivative of an
initial kernel path. The path starts from a kernel that is already
irrelevant, so the base point in the chart is the actual
marked output of the preceding shell (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgSampledSuffixBeta_hasDerivAt_of_proposition2
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (n : ℕ) (δ : ℝ)
    (I : ℂ → JetKernelTreeFlowSpace p C D 0) (dI : JetKernelTreeFlowSpace p C D 0)
    (t : ℂ) (hI : HasDerivAt I dI t)
    (hP : JetFlowProposition2StatementWithSampling C CMark g D H (I t).val n δ
      (JetKernelTreeFlowSpace p C D) (jetKernelTreeFlowChart p C D)) :
    ∃ v : JetFlowLocalVector,
      HasDerivAt (fun u => jetFlowLocalEncode
        (jetFlowBetaFromWithSampling (jetKernelCanonicalIntegration g) D H (I u).val n)) v t ∧
      ‖v‖ ≤ CMark * jetFlowDecay ^ n * ‖dI‖ := by
  obtain ⟨x₀, hx₀, F, B, ⟨r, hr, hmodel⟩, hF, hB, hF₂, hDF, hDB, hrest⟩ := hP
  have hx : x₀ = I t := by
    apply Subtype.ext
    exact hx₀.trans ((I t).property.1.trim_eq D 0)
  let η (u : ℂ) : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) n := (I u - I t, 0)
  have hη : HasDerivAt η (dI, 0) t := (hI.sub_const (I t)).prodMk (hasDerivAt_const t _)
  have hη₀ : η t = 0 := by simp [η]
  have hcomp := hB.hasFDerivAt.comp_hasDerivAt_of_eq t hη hη₀.symm
  refine ⟨_, hcomp.congr_of_eventuallyEq ?_, hDB dI⟩
  have hnear : ∀ᶠ u in 𝓝 t, ‖η u‖ < r := by
    have hc := hη.continuousAt.norm
    simpa only [hη₀, norm_zero] using hc.tendsto.eventually_lt_const (by simpa [hη₀] using hr)
  filter_upwards [hnear] with u hu
  change _ = B (η u)
  rw [(hmodel (η u) hu).2]
  have hxu : x₀ + (η u).1 = I u := by simp [hx, η]
  rw [hxu, show (η u).2 = 0 from rfl, jetPropagatorMark_historyAdd_zero]
  rfl

end TiltedIsing.Impl.RG
