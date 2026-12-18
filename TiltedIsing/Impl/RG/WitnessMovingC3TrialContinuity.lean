-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialCurvature
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialContinuity
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedTunedChart
import all TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import all TiltedIsing.Impl.RG.CriticalFlowUniformScalarContinuity
import TiltedIsing.Impl.RG.CriticalFlowNativeReference
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowMatchingCurvature
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Trial continuity for C.3 fixed-weight fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 TiltedIsing.Impl.Transfer
open scoped ENNReal

private theorem c3_uniformForcing_continuous_of_trialBudgets
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b),
    s.val ≤ S →
    ∀ {Y : Type} [TopologicalSpace Y] [Nonempty Y]
      (i : Y → W.weights) (y : Y → DressedSourceParameter s.val b),
    let O (x : Y) := P.O (i x) (y x)
    (∀ ν, Continuous fun x => (O x).shell.p ν) →
    (Continuous fun z : Y × (ℝ × ℝ) => (O z.1).A z.2) →
    (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (O z.1).shell ν z.2) →
    (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2) →
    ∃ εmax > 0,
    let D (x : Y) := O x
    let sh := s
    ∀ {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z],
    ∀ (f : Z → Y), Continuous f →
    ∀ (V : ∀ y : Z, JetKernel (D (f y)).shell.p) (t : Z → ℝ),
    ∀ (C : JetFlowConstants), @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
    ∀ {ε r δ B G : ℝ}, 0 < ε → ε ≤ εmax → ε ≤ C.ε₀ →
    0 ≤ r → r ≤ ε → 0 ≤ δ → δ ≤ ε → 0 ≤ G → G * sh.val ≤ 1/8 →
    (∀ y, |t y| + criticalFlowHistoryDecayConstant * r ≤ ε) → Continuous t →
    (∀ n a x, Continuous fun y => (V y).value n a x) →
    (∀ y, (V y).normAt C.κ C.ρ sh.val ≤ ENNReal.ofReal B) →
    (∀ y, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (V y) (D (f y)).shell 0).normAt
      C.κ C.ρ (infraredScale (D (f y)).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
    (∀ y (z : ℕ → ℂ) k, (∀ l, ‖z l‖ ≤ ε) →
      SourceRGShellBounds (D (f y)) k C.κ C.c₁ C.cΓ (criticalComplexShells (D (f y)) z false k)) →
    (∀ y k w q, q ∈ adaptedInfraredMomentumAnnulus (D (f y)) k →
      ‖localDispersion (D (f y)).shell w q - linearDispersion (D (f y)).shell w q‖ ≤
        G * infraredScale (D (f y)).shell k ^ 2) →
    ∀ j, Continuous (fun u : Z × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
        (D (f u.1)) (V u.1) (sourceCriticalHistoryOfCoordinates (t u.1)
          (coefficientRgHistoryOfCoordinateBall u.2)) j))) := by
  obtain ⟨S₁, m, Cref, hS₁, hm, _, hReference⟩ :=
    physicalPacketFive_c3ReferenceShellBounds_before_member support hsupport
  let Yref := {u : (W : CoefficientRgCompactLiquidWeightSet) ×
      (s : {x : ℝ // 0 < x}) × (b : ℝ) ×
      C3FirstStepMember W support s b × W.weights × DressedSourceParameter s.val b //
    u.2.1.val ≤ S₁}
  let Dref (u : Yref) := u.val.2.2.2.1.O u.val.2.2.2.2.1 u.val.2.2.2.2.2
  have hRefAt (u : Yref) := hReference u.val.1 u.val.2.1 u.val.2.2.1
    u.val.2.2.2.1 u.property u.val.2.2.2.2.1 u.val.2.2.2.2.2
  obtain ⟨e₁, _, he₁, _, hAdmissible⟩ := criticalReference_admissible_of_shellBounds Dref
    Cref.κ_pos Cref.c₁_pos Cref.cΓ_pos hm (fun u => (hRefAt u).1) (fun u z k hz => (hRefAt u).2 z k hz)

  obtain ⟨S₂,hS₂,hContinuity⟩ :=
    c3_uniformScalarContinuity_on_weightCurve support hsupport
  obtain ⟨I, _, S₃, _, _, _, _, hI, _, hS₃, _, _, _, _, hGeometry⟩ :=
    movingC3Correction_physicalJets_of_supportBound support hsupport
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃), ?_⟩
  intro W s b P hs Y _ _ i y O hp hA hL hD
  obtain ⟨e₂,he₂,hContinuity⟩ := hContinuity W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i y hA
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro D sh
  have hS (v : Y) : (D v).shell.dStar = sh :=
    (P.chart (i v) (y v)).1
  have hOps := coefficientRgSampledChartOperators_continuous_of_joint D hA
  let e := Complex.equivRealProdCLM
  let J := ‖e.symm.toContinuousLinearMap‖ * I * ‖e.toContinuousLinearMap‖
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hInv (x : Y) : ‖jetAdaptedMomentumInverse (D x)‖ ≤ J := by
    have hBare : (P.source (i x)).chart.D = kasteleynBareDispersion (i x).val := by
      change (P.source (i x)).toDressedDispersionSourceData.chart.D = _
      rw [P.source_eq]
      rfl
    have hProfile : (P.source (i x)).chart.chi = Reference.GMT17NativeShell.unitProfile := by
      change (P.source (i x)).toDressedDispersionSourceData.chart.chi = _
      rw [P.source_eq]
      rfl
    have hBound := (hGeometry (i x).val (P.fast (i x)) hBare hProfile (P.support_eq (i x)).le
      (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) (y x) (D x) (P.chart (i x) (y x))).1
    unfold jetAdaptedMomentumInverse
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    change ‖e.symm.toContinuousLinearMap‖ * ‖(D x).A.symm.toContinuousLinearMap.comp
      e.toContinuousLinearMap‖ ≤ J
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
      (by simpa only [J, mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBound (norm_nonneg _)) (norm_nonneg _))
  intro Z _ _ _ f hf V t C hC ε r δ B G he hemax heC hr hre hδ hδε hG hCap ht htCont hCoeff hNorm
    hTrim hShell hTaylor
  let X := Z × CoefficientRgHistoryCoordinateBall r
  let u₀ (u : X) := f u.1
  have hy : Continuous u₀ := hf.comp continuous_fst
  let compactHistory : CompactSpace (CoefficientRgHistoryCoordinateBall r) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  let H (u : X) := sourceCriticalHistoryOfCoordinates (t u.1) (coefficientRgHistoryOfCoordinateBall u.2)
  let R (u : X) := criticalCausalNormalization (criticalCanonicalNormalizationJet (D (u₀ u)) (H u).lambda)
  let z (u : X) := criticalComplexScalarHistory (D (u₀ u)) (fun k => ((H u).lambda k : ℂ))
  let ζ (u : X) (k : ℕ) := 1 + ((R u).z (k + 1) : ℂ)
  have hEntry (k : ℕ) : Continuous fun u : X => u.2.val k :=
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  have hq (k : ℕ) : Continuous fun u : X => (H u).q k := by
    have hConst : Continuous (fun _ : X => criticalTailRatio ^ k) := continuous_const
    exact (hConst.smul (hEntry k).fst).prodMk (hConst.smul (hEntry k).snd.fst)
  have hl (k : ℕ) : Continuous fun u : X => (H u).lambda k :=
    (htCont.comp continuous_fst).add (continuous_finsetSum _ fun j _ =>
      (hEntry j).snd.snd.const_mul (criticalTailRatio ^ j))
  have hSmall (u : X) : SourceCriticalHistorySmall (H u) ε r :=
    sourceCriticalHistorySmall_of_coordinates hr hre (ht u.1) _ (packetFour_historyBall_norm_le _)
  obtain ⟨hzc, hZc⟩ := hContinuity u₀ hy (fun u => (H u).lambda) hl
    (fun u k => ((hSmall u).1 k).trans (hemax.trans (min_le_right _ _)))
  have hM (u : X) : |t u.1| + criticalFlowHistoryDecayConstant *
      ‖(coefficientRgHistoryOfCoordinateBall u.2).2.2‖ ≤ ε := by
    have hd : 0 ≤ criticalFlowHistoryDecayConstant := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans (packetFour_historyBall_norm_le u.2)) hd)).trans (ht u.1)
  have hAd (u : X) := (hAdmissible
    ⟨⟨W, s, b, P, i (u₀ u), y (u₀ u)⟩, hs.trans (min_le_left _ _)⟩ (H u).lambda ε
    (|t u.1| + criticalFlowHistoryDecayConstant * ‖(coefficientRgHistoryOfCoordinateBall u.2).2.2‖)
    he (hemax.trans (min_le_left _ _))
    (by positivity [show 0 ≤ criticalFlowHistoryDecayConstant from
      inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)]) (hM u)
    (criticalHistoryQuartic_abs_le _ _)).1
  have hZeq (u : X) (k : ℕ) : z u k = ((R u).z k : ℂ) := (hAd u k).1
  have hZsmall (u : X) (k : ℕ) : ‖z u k‖ ≤ ε := (hAd u k).2.2.1.le
  have hRatio (u : X) (k : ℕ) : ‖ζ u k - 1‖ ≤ ε := by
    change ‖1 + ((R u).z (k + 1) : ℂ) - 1‖ ≤ ε
    rw [add_sub_cancel_left, ← hZeq]
    exact hZsmall u (k + 1)
  have hRun (u : X) (k : ℕ) :
      SourceRGShellBounds (D (u₀ u)) k C.κ C.c₁ C.cΓ
        (criticalCausalShells (criticalHalfCutoff (D (u₀ u)))
          (criticalMatchingShell (criticalHalfCutoff (D (u₀ u))) (adaptedInfraredCutoff (D (u₀ u)) 0) false)
          (R u).z (R u).Z false k) := by
    have hRunEq := criticalComplexShells_ofReal (D (u₀ u)) (R u).z (R u).z_zero false k
    change criticalComplexShells (D (u₀ u)) (fun j => ((R u).z j : ℂ)) false k =
      criticalCausalShells (criticalHalfCutoff (D (u₀ u)))
        (criticalMatchingShell (criticalHalfCutoff (D (u₀ u))) (adaptedInfraredCutoff (D (u₀ u)) 0) false)
        (R u).z (R u).Z false k at hRunEq
    rw [← hRunEq, ← funext (hZeq u)]
    exact hShell u.1 (z u) k (hZsmall u)
  let lift : X × (ℝ × ℝ) → Y × (ℝ × ℝ) := fun u => (u₀ u.1,u.2)
  have hLift : Continuous lift := (hy.comp continuous_fst).prodMk continuous_snd
  have hProfile : Continuous fun u : X × (ℝ × ℝ) => (D (u₀ u.1)).shell.chi u.2 :=
    (TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous.comp continuous_snd).congr
      (fun u => congrFun (P.outerProfile (i (u₀ u.1)) (y (u₀ u.1))).symm u.2)
  have hDen (u : X) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
      (hq : q ∈ adaptedInfraredMomentumAnnulus (D (u₀ u)) k) :
      (1 + ((R u).z k : ℂ) * (adaptedInfraredCutoff (D (u₀ u)) k q : ℂ)) *
        linearDispersion (D (u₀ u)).shell w q +
        (localDispersion (D (u₀ u)).shell w q - linearDispersion (D (u₀ u)).shell w q) /
          ((R u).Z (k - 1) : ℂ) ≠ 0 := by
    apply hmsosI103SampledCausalDenominator_ne_of_quadraticBound (D (u₀ u)) (R u).z (R u).Z
      (R u).Z_zero (fun j => ((R u).step j).2) hG (by rw [hS]; exact hCap) (hTaylor u.1) k _ w q hq
    intro j _
    have h := hZsmall u j
    rw [hZeq, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (heC.trans (C.epsilon_le.trans ((min_le_left _ _).trans (by norm_num))))
  exact hmsosI103SampledCausalReadouts_continuous_of_chart (fun u : X => D (u₀ u)) (fun u => V u.1)
    H sh C hC hδ hδε heC hJ
    (fun u => hS (u₀ u)) (hOps.2.comp hy) (fun u => hInv (u₀ u))
    (fun w => (hp w).comp hy) (hA.comp hLift) hProfile
    (fun w => (hL w).comp hLift) (fun w => (hD w).comp hLift)
    (fun n a q => (hCoeff n a q).comp continuous_fst) (fun u => hNorm u.1) (fun u => hTrim u.1)
    hq hl hzc hZc hRatio (fun u k => packetFour_historyLocal_le (H u) (ζ u) hr (hSmall u) k)
    hRun hDen

/-- Keep a common trial radius when continuity is needed only within each
fixed-weight parameter fibre. The chart inverse is bounded uniformly by the
selected support constant. -/
theorem physicalPacketFive_c3UniformTrialContinuity_of_initialBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {u : ℝ // 0 < u}) :
    ∃ (S : ℝ) (C : JetFlowConstants), 0 < S ∧ C.κ ≤ κmax.val ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {u : ℝ // 0 < u}) (b : ℝ)
        (P : C3FirstStepMember W support s b), s.val ≤ S →
      ∀ {Y : Type} [TopologicalSpace Y] [Nonempty Y]
        (i : Y → W.weights) (y : Y → DressedSourceParameter s.val b),
      let O (x : Y) := P.O (i x) (y x)
      (∀ ν, Continuous fun x => (O x).shell.p ν) →
      (Continuous fun z : Y × (ℝ × ℝ) => (O z.1).A z.2) →
      (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => linearDispersion (O z.1).shell ν z.2) →
      (∀ ν, Continuous fun z : Y × (ℝ × ℝ) => localDispersion (O z.1).shell ν z.2) →
      ∃ emax > 0,
      let D (x : Y) := O x
      let sh := s
      ∀ {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z],
      ∀ (f : Z → Y), Continuous f →
      ∀ (V : ∀ z : Z, JetKernel (D (f z)).shell.p) (r e d B : ℝ),
      let L (z : Z) := (V z).localReadout (infraredScale (criticalHalfCutoff (D (f z))).shell 0)
      let t (z : Z) := (L z).quartic.re
      0 < e → e ≤ emax → 0 ≤ r → r ≤ e → 0 ≤ d → d ≤ e →
      (∀ z, |t z| + criticalFlowHistoryDecayConstant*r ≤ e) →
      (∀ n a x, Continuous fun z => (V z).value n a x) →
      (∀ z, (V z).normAt C.κ C.ρ sh.val ≤ ENNReal.ofReal B) →
      (∀ z, (@JetKernel.trim (jetF54SamplingKernel (D (f z))) _ (V z) (D (f z)).shell 0).normAt
        C.κ C.ρ (infraredScale (D (f z)).shell 0) ≤ ENNReal.ofReal (3*C.cS*d)) →
      Continuous (fun z => jetFlowLocalEncode (L z)) ∧
      ∀ j, Continuous (fun u : Z × CoefficientRgHistoryCoordinateBall r =>
        sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
          (D (f u.1)) (V u.1) (sourceCriticalHistoryOfCoordinates (t u.1)
            (coefficientRgHistoryOfCoordinateBall u.2)) j))) := by
  obtain ⟨Sa,Ga,hSa,hGa,hAnn⟩ := physicalPacketFive_c3TrialCurvature_on_member support hsupport
  obtain ⟨Sb,hSb,hForce⟩ := c3_uniformForcing_continuous_of_trialBudgets support hsupport
  obtain ⟨ra,Sc,κ,c₁,cΓ,_,_,_,hra,hSc,hκ,h₁,hΓ,_,_,_,hShell⟩ :=
    physicalPacketFive_c3CurvatureShells_on_member support hsupport
  let sampler : JetSamplingKernel := lastMode_commonF54SamplingKernel
  obtain ⟨κc,hκc,hChoose⟩ := jetFlow_choose_calculus_constants
  let k : {u : ℝ // 0 < u} := ⟨min (min κ κc) κmax.val,
    lt_min (lt_min hκ hκc) κmax.property⟩
  obtain ⟨C,hCκ,hC₁,hCΓ,hCalc⟩ := hChoose k ((min_le_left _ _).trans (min_le_right _ _))
    c₁ cΓ h₁ hΓ
  refine ⟨min Sa (min Sb Sc),C,lt_min hSa (lt_min hSb hSc),
    hCκ.trans_le (min_le_right _ _),?_⟩
  intro W s b P hs Y _ _ i y O hp hA hLin hDisp
  obtain ⟨ef,hef,hF⟩ := hForce W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    i y hp hA hLin hDisp
  refine ⟨min ef (min ra C.ε₀),lt_min hef (lt_min hra C.epsilon_pos),?_⟩
  intro D sh Z _ _ _ f hf V r e d B L t he hemax hr hre hd hde ht hCoeff hNorm hTrim
  have hS (z : Z) : (D (f z)).shell.dStar = sh :=
    (P.chart (i (f z)) (y (f z))).1
  have hScale (z : Z) : infraredScale (criticalHalfCutoff (D (f z))).shell 0 = sh.val / 2 := by
    rw [criticalHalfCutoff_scale, infraredScale_succ, infraredScale, pow_zero, div_one, hS z]
  have hL : Continuous (fun z => jetFlowLocalEncode (L z)) := by
    apply coefficientRgSampledReadout_continuous_of_normBound
      (fun z => (D (f z)).shell.p) V (fun z => infraredScale (criticalHalfCutoff (D (f z))).shell 0)
      (by simp only [hScale]; exact continuous_const)
      (fun z => by rw [hScale]; exact half_pos sh.property)
      C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) sh.property hNorm
    exact fun n _ a x => hCoeff (n+1) a x.val
  refine ⟨hL,?_⟩
  have hT : Continuous t := Complex.continuous_re.comp hL.snd.snd
  obtain ⟨hCap,hTaylor⟩ := hAnn W s b P (hs.trans (min_le_left _ _))
  apply hF f hf V t C hCalc he (hemax.trans (min_le_left _ _))
    (hemax.trans ((min_le_right _ _).trans (min_le_right _ _))) hr hre hd hde hGa.le hCap ht hT
    hCoeff hNorm
  · intro z
    let E := D (f z)
    have hEq : @JetKernel.trim lastMode_commonF54SamplingKernel _ (V z) E.shell 0 =
        @JetKernel.trim (jetF54SamplingKernel E) _ (V z) E.shell 0 := by
      unfold JetKernel.trim
      apply congrArg (fun f => (V z).retainIrrelevant.add (JetKernel.ofRelative _ f))
      funext n a x
      rcases n with _ | _ | _ | _ | n <;>
        simp only [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
          JetKernel.quarticTrimCoefficient, jetTaylorSampling, (lastMode_commonF54SamplingKernel_eq_on_chart E 0).1]
    rw [hEq]
    exact hTrim z
  · intro z u j hu
    have h := ((hShell W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (i (f z)) (y (f z))).2 u (fun k => (hu k).trans
        (hemax.trans ((min_le_right _ _).trans (min_le_left _ _)))) j).1
    obtain ⟨hSupport,⟨hTree⟩⟩ := h.1
    rw [hCκ,hC₁,hCΓ]
    exact ⟨⟨hSupport,⟨hTree.shrinkSpatialExponent k.property.le
      ((min_le_left _ _).trans (min_le_left _ _))⟩⟩,h.2⟩
  · intro z
    exact hTaylor (i (f z)) (y (f z))

end TiltedIsing.Impl.RG.Packet3
