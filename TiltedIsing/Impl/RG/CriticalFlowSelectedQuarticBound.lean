-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
public import TiltedIsing.Impl.RG.CriticalFlowColdMatching
public import TiltedIsing.Impl.RG.CriticalFlowColdSelection
public import TiltedIsing.Impl.RG.CriticalFlowMatchingCurvature
public import TiltedIsing.Impl.RG.CriticalFlowMovingForcing
public import TiltedIsing.Impl.RG.CriticalFlowOuterCoefficients
public import TiltedIsing.Impl.RG.CriticalFlowUniformOriginalComparison
import Mathlib.Tactic
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CriticalFlowBrouwer
import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
import TiltedIsing.Impl.RG.CriticalFlowColdOrdinary
import TiltedIsing.Impl.RG.CriticalFlowCurvatureShells
import TiltedIsing.Impl.RG.CriticalFlowMatchedShells
import TiltedIsing.Impl.RG.CriticalFlowMatchingCurvature
import TiltedIsing.Impl.RG.CriticalFlowMovingChart
import TiltedIsing.Impl.RG.CriticalFlowNativeReference
import TiltedIsing.Impl.RG.CriticalFlowOuterCoefficients
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowUniformOriginalComparison
import TiltedIsing.Impl.RG.CriticalFlowUniformScalarContinuity
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
import all TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import all TiltedIsing.Impl.RG.CriticalFlowPairedHistory

/-! # Uniform cold quartic control on the selected match -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51 TiltedIsing.Impl.Transfer
open scoped ENNReal Topology

local instance packetFourUniformColdOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
/-- Joint continuity of each actual native forcing coordinate follows by
applying the sampled recursion to the corrected endpoint with its
ordinary norm and trim reserves. The auxiliary radius precedes the
trial history and depth (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem physicalPacketFour_uniformNativeForcing_continuous_of_trialBudgets
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∃ εmax > 0, ∀ i : W.weights,
    let Y := DressedSourceParameter s.val b
    let D (y : Y) := physicalNativeShellChart (movingNativeChart (P.O i y))
    let sh := movingNativeScale s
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
  obtain ⟨S₁, e₁, _, hS₁, he₁, _, hAdmissible⟩ :=
    criticalReference_admissible_on_packetOneMember support hsupport
  obtain ⟨S₂,hS₂,hContinuity⟩ :=
    physicalPacketFour_uniformScalarContinuity_of_supportBound support hsupport
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W s b P hs
  obtain ⟨e₂,he₂,hContinuity⟩ := hContinuity W s b P (hs.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro i Y D sh
  obtain ⟨hp, hA, _, hL, hD⟩ := physicalPacketFour_outerChart_continuous P i
  let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let compactParameter : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  have hS (y : Y) : (D y).shell.dStar = sh :=
    congrArg movingNativeScale (show (P.O i y).shell.dStar = s from (P.chart i y).1)
  have hOps := coefficientRgSampledChartOperators_continuous_of_joint D hA
  obtain ⟨v, _, hInv⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set Y).Nonempty from ⟨y₀, Set.mem_univ _⟩) hOps.2.norm.continuousOn
  intro Z _ _ _ f hf V t C hC ε r δ B G he hemax heC hr hre hδ hδε hG hCap ht htCont hCoeff hNorm
    hTrim hShell hTaylor
  let X := Z × CoefficientRgHistoryCoordinateBall r
  let y (u : X) := f u.1
  have hy : Continuous y := hf.comp continuous_fst
  let compactHistory : CompactSpace (CoefficientRgHistoryCoordinateBall r) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  let H (u : X) := sourceCriticalHistoryOfCoordinates (t u.1) (coefficientRgHistoryOfCoordinateBall u.2)
  let R (u : X) := criticalCausalNormalization (criticalCanonicalNormalizationJet (D (y u)) (H u).lambda)
  let z (u : X) := criticalComplexScalarHistory (D (y u)) (fun k => ((H u).lambda k : ℂ))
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
  obtain ⟨hzc, hZc⟩ := hContinuity i y hy (fun u => (H u).lambda) hl
    (fun u k => ((hSmall u).1 k).trans (hemax.trans (min_le_right _ _)))
  have hM (u : X) : |t u.1| + criticalFlowHistoryDecayConstant *
      ‖(coefficientRgHistoryOfCoordinateBall u.2).2.2‖ ≤ ε := by
    have hd : 0 ≤ criticalFlowHistoryDecayConstant := inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans (packetFour_historyBall_norm_le u.2)) hd)).trans (ht u.1)
  have hAd (u : X) := (hAdmissible W s b P (hs.trans (min_le_left _ _)) i (y u)
    (t u.1) ε (coefficientRgHistoryOfCoordinateBall u.2) he (hemax.trans (min_le_left _ _))
    (hM u)).1
  have hZeq (u : X) (k : ℕ) : z u k = ((R u).z k : ℂ) := (hAd u k).1
  have hZsmall (u : X) (k : ℕ) : ‖z u k‖ ≤ ε := (hAd u k).2.2.1.le
  have hRatio (u : X) (k : ℕ) : ‖ζ u k - 1‖ ≤ ε := by
    change ‖1 + ((R u).z (k + 1) : ℂ) - 1‖ ≤ ε
    rw [add_sub_cancel_left, ← hZeq]
    exact hZsmall u (k + 1)
  have hRun (u : X) (k : ℕ) :
      SourceRGShellBounds (D (y u)) k C.κ C.c₁ C.cΓ
        (criticalCausalShells (criticalHalfCutoff (D (y u)))
          (criticalMatchingShell (criticalHalfCutoff (D (y u))) (adaptedInfraredCutoff (D (y u)) 0) false)
          (R u).z (R u).Z false k) := by
    have hRunEq := criticalComplexShells_ofReal (D (y u)) (R u).z (R u).z_zero false k
    change criticalComplexShells (D (y u)) (fun j => ((R u).z j : ℂ)) false k =
      criticalCausalShells (criticalHalfCutoff (D (y u)))
        (criticalMatchingShell (criticalHalfCutoff (D (y u))) (adaptedInfraredCutoff (D (y u)) 0) false)
        (R u).z (R u).Z false k at hRunEq
    rw [← hRunEq, ← funext (hZeq u)]
    exact hShell u.1 (z u) k (hZsmall u)
  let lift : X × (ℝ × ℝ) → Y × (ℝ × ℝ) := fun u => (y u.1,u.2)
  have hLift : Continuous lift := (hy.comp continuous_fst).prodMk continuous_snd
  have hProfile : Continuous fun u : X × (ℝ × ℝ) => (D (y u.1)).shell.chi u.2 :=
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey.1.continuous.comp continuous_snd
  have hDen (u : X) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ)
      (hq : q ∈ adaptedInfraredMomentumAnnulus (D (y u)) k) :
      (1 + ((R u).z k : ℂ) * (adaptedInfraredCutoff (D (y u)) k q : ℂ)) *
        linearDispersion (D (y u)).shell w q +
        (localDispersion (D (y u)).shell w q - linearDispersion (D (y u)).shell w q) /
          ((R u).Z (k - 1) : ℂ) ≠ 0 := by
    apply hmsosI103SampledCausalDenominator_ne_of_quadraticBound (D (y u)) (R u).z (R u).Z
      (R u).Z_zero (fun j => ((R u).step j).2) hG (by rw [hS]; exact hCap) (hTaylor u.1) k _ w q hq
    intro j _
    have h := hZsmall u j
    rw [hZeq, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (heC.trans (C.epsilon_le.trans ((min_le_left _ _).trans (by norm_num))))
  exact hmsosI103SampledCausalReadouts_continuous_of_chart (fun u : X => D (y u)) (fun u => V u.1)
    H sh C hC hδ hδε heC (norm_nonneg (jetAdaptedMomentumInverse (D v)))
    (fun u => hS (y u)) (hOps.2.comp hy) (fun u => hInv (Set.mem_univ (y u)))
    (fun w => (hp w).comp hy) (hA.comp hLift) hProfile
    (fun w => (hL w).comp hLift) (fun w => (hD w).comp hLift)
    (fun n a q => (hCoeff n a q).comp continuous_fst) (fun u => hNorm u.1) (fun u => hTrim u.1)
    hq hl hzc hZc hRatio (fun u k => packetFour_historyLocal_le (H u) (ζ u) hr (hSmall u) k)
    hRun hDen

/-- The actual native shell controls and curvature are paid before
selection. Only the ordinary and trimmed endpoint reserves and
coefficientwise endpoint continuity enter the finite-prefix calculation.
The initial quartic is read from the same corrected endpoint as the
matching map (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem physicalPacketFour_uniformTrialContinuity_of_initialBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {u : ℝ // 0 < u}) :
    ∃ (S : ℝ) (C : JetFlowConstants), 0 < S ∧ C.κ ≤ κmax.val ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {u : ℝ // 0 < u}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S → ∃ emax > 0, ∀ i : W.weights,
      let Y := DressedSourceParameter s.val b
      let D (y : Y) := physicalNativeShellChart (movingNativeChart (P.O i y))
      let sh := movingNativeScale s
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
  obtain ⟨Sa,Ga,hSa,hGa,hAnn⟩ := physicalPacketFour_trialCurvature_on_member support hsupport
  obtain ⟨Sb,hSb,hForce⟩ := physicalPacketFour_uniformNativeForcing_continuous_of_trialBudgets support hsupport
  obtain ⟨ra,Sc,κ,c₁,cΓ,_,_,_,hra,hSc,hκ,h₁,hΓ,_,_,_,hShell⟩ :=
    physicalPacketFour_curvatureShells_on_member support hsupport
  let sampler : JetSamplingKernel := lastMode_commonF54SamplingKernel
  obtain ⟨κc,hκc,hChoose⟩ := jetFlow_choose_calculus_constants
  let k : {u : ℝ // 0 < u} := ⟨min (min κ κc) κmax.val,
    lt_min (lt_min hκ hκc) κmax.property⟩
  obtain ⟨C,hCκ,hC₁,hCΓ,hCalc⟩ := hChoose k ((min_le_left _ _).trans (min_le_right _ _))
    c₁ cΓ h₁ hΓ
  refine ⟨min Sa (min Sb Sc),C,lt_min hSa (lt_min hSb hSc),
    hCκ.trans_le (min_le_right _ _),?_⟩
  intro W s b P hs
  obtain ⟨ef,hef,hF⟩ := hForce W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨min ef (min ra C.ε₀),lt_min hef (lt_min hra C.epsilon_pos),?_⟩
  intro i Y D sh Z _ _ _ f hf V r e d B L t he hemax hr hre hd hde ht hCoeff hNorm hTrim
  have hS (z : Z) : (D (f z)).shell.dStar = sh := congrArg movingNativeScale
    (show (P.O i (f z)).shell.dStar = s from (P.chart i (f z)).1)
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
  apply hF i f hf V t C hCalc he (hemax.trans (min_le_left _ _))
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
      i (f z)).2 u (fun k => (hu k).trans
        (hemax.trans ((min_le_right _ _).trans (min_le_left _ _)))) j).1
    obtain ⟨hSupport,⟨hTree⟩⟩ := h.1
    rw [hCκ,hC₁,hCΓ]
    exact ⟨⟨hSupport,⟨hTree.shrinkSpatialExponent k.property.le
      ((min_le_left _ _).trans (min_le_left _ _))⟩⟩,h.2⟩
  · intro z
    exact hTaylor i (f z)

/-- The cold norm bounds give an invariant matching ball with a
prefactor chosen before the temperature amplitude. On this ball the
compact history graph and Brouwer give a matched initial readout with a
linear bound on the selected history coordinates and
admissibility at every depth (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_coldMatchWithLinearBound_of_trajectoryComparison_and_readoutBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S e₀ c κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
    ∀ A : ℝ, 0 < A → ∃ M L₀ : ℝ, 0 < M ∧ 0 < L₀ ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∀ (i : W.weights) (e d : ℝ),
    0 < e → e ≤ e₀ → 0 < d → d ≤ 1 → A * d ≤ min (c * e) (e ^ 2) →
    ∀ (hChart : M * d ≤ b * s.val),
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ M * d}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val, v.property.trans hChart⟩
    let D (v : K) := physicalNativeShellChart (movingNativeChart (P.O i (y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wa => (L v).slope wa.1 wa.2)
    (∀ v, (V v).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0).normAt
        κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal (A * d) ∧
      |t v| ≤ A * d ∧ ‖packetFourMatchingParameter (p v) - v.val‖ ≤ A * d) →
    Continuous (fun v => jetFlowLocalEncode (L v)) →
    (∀ j, Continuous (fun u : K × CoefficientRgHistoryCoordinateBall (c * e) =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B u.1
        (sourceCriticalHistoryOfCoordinates (t u.1) (coefficientRgHistoryOfCoordinateBall u.2)) j)))) →
    ∃ (v : K) (x : SourceCriticalCoordinates),
      let H := sourceCriticalHistoryOfCoordinates (t v) x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) H.lambda)
      let z := criticalComplexScalarHistory (D v) (fun j => (H.lambda j : ℂ))
      ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c * e ∧ SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep (B v) H ∧
      L v = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ))).localCoefficients 0 ∧
      (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
      ∀ j, 0 < R.Z j := by
  classical
  obtain ⟨S, e₀, c, C, κ, ρ, hS, he₀, hc, hC, hκ, hκmax, hρ, hTail⟩ :=
    physicalPacketFour_pairedHistory_of_trajectoryComparison support hsupport κmax hTrajectory
  refine ⟨min S 1, e₀, c, κ, ρ, lt_min hS one_pos, he₀, hc, hκ, hκmax, hρ, ?_⟩
  intro A hA
  let L₀ := C * (2 * A + A ^ 2)
  let M := 3 * (L₀ + A) + 1
  have hM : 0 < M := by dsimp only [M, L₀]; positivity
  have hL₀ : 0 < L₀ := by dsimp only [L₀]; positivity
  refine ⟨M, L₀, hM, hL₀, ?_⟩
  intro W s b P hs i e d he he₀' hd hd₁ hdSmall hChart K y D V L t B p hData hL hCont
  let a (v : K) := A*d + infraredScale (criticalHalfCutoff (D v)).shell 0 * |t v| + (t v)^2
  have hSmall (v : K) :=
    hTail W s b P (hs.trans (min_le_left _ _)) i (y v) (V v) (hData v).1
      e (A * d) (t v) he he₀' (mul_nonneg hA.le hd.le) (hdSmall.trans (min_le_right _ _))
      ((hData v).2.2.1.trans (hdSmall.trans (min_le_left _ _))) (hData v).2.1
  choose x hx using hSmall
  have hxnorm (v : K) : ‖x v‖ ≤ L₀ * d := by
    have hScale : infraredScale (criticalHalfCutoff (D v)).shell 0 = s.val / 4 := by
      rw [criticalHalfCutoff_scale, infraredScale_succ]
      change (P.O i (y v)).shell.dStar.val / 2 / (2 : ℝ)^0 / 2 = _
      have hu : (P.O i (y v)).shell.dStar = s := (P.chart i (y v)).1
      rw [hu, pow_zero, div_one]
      ring
    have hScale₁ : infraredScale (criticalHalfCutoff (D v)).shell 0 ≤ 1 := by
      rw [hScale]
      linarith [hs.trans (min_le_right S 1)]
    have ht := (hData v).2.2.1
    have hq := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs, mul_pow] at hq
    have hdSq : d ^ 2 ≤ d := by
      simpa only [pow_two] using mul_le_of_le_one_left hd.le hd₁
    have hSq : (t v)^2 ≤ A^2 * d := hq.trans
      (mul_le_mul_of_nonneg_left hdSq (sq_nonneg A))
    have ha : a v ≤ (2 * A + A^2) * d := by
      dsimp only [a]
      calc
        _ ≤ A*d + |t v| + (t v)^2 := add_le_add
          (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hScale₁)) le_rfl
        _ ≤ A*d + A*d + A^2*d := add_le_add (add_le_add le_rfl ht) hSq
        _ = _ := by ring
    exact (hx v).2.1.trans ((mul_le_mul_of_nonneg_left ha hC.le).trans_eq (by dsimp only [L₀]; ring))
  let q (v : K) := criticalPlusQuadratic (criticalHistoryQuadratic (x v) 0)
  have hΦ (v : K) :
      physicalChartParameterNorm (v.val + packetFourMatchingParameter (q v - p v)) ≤ M*d := by
    have heq : v.val + packetFourMatchingParameter (q v - p v) =
        packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val) := by
      apply Prod.ext
      · simp only [packetFourMatchingParameter, Prod.fst_add, Prod.fst_sub, sub_div]
        abel
      · simp only [packetFourMatchingParameter, Prod.snd_add, Prod.snd_sub]
        abel
    rw [heq]
    have hq₀ : ‖criticalHistoryQuadratic (x v) 0‖ ≤ ‖x v‖ := by
      simpa only [pow_zero, one_mul] using criticalHistoryQuadratic_le (x v) 0
    have hq := (packetFour_scaledPlus_norm_le (criticalHistoryQuadratic (x v) 0)).trans
      (hq₀.trans (hxnorm v))
    calc
      _ ≤ 3 * ‖packetFourMatchingParameter (q v) - (packetFourMatchingParameter (p v) - v.val)‖ :=
        packetFour_chartNorm_le_three_norm _
      _ ≤ 3 * (L₀ * d + A * d) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hq (hData v).2.2.2)) (by norm_num)
      _ ≤ M * d := by dsimp only [M]; nlinarith only [hd.le]
  obtain ⟨v, hr, hf, hi⟩ := physicalPacketFour_match_of_finitePrefix_of_selfMap
    hBrouwer P i (mul_pos hM hd) hChart V x (fun v => (hData v).1) (fun v =>
      ⟨(hx v).1, (hx v).2.2.1, (hx v).2.2.2.1, (hx v).2.2.2.2.1⟩) hL hCont hΦ
  have hAdm := (hx v).2.2.2.2.2.2
  exact ⟨v, x v, hxnorm v, (hx v).1, hr, hf, hi,
    fun j => ⟨(hAdm.1 j).1, (hAdm.1 j).2.2⟩, hAdm.2.1⟩

/-- One pair of spatial and degree weights pays both the two-history
proof and the finite-prefix continuity proof. At a physical endpoint
continuous coefficientwise and uniformly bounded in these weights,
the cold marked budgets give one matched point and admittable
reference ratios at every depth (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_uniformMatchWithLinearBound_of_trajectoryComparison_and_endpointBudgets
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S e₀ c κ ρ : ℝ,
      0 < S ∧ 0 < e₀ ∧ 0 < c ∧ 0 < κ ∧ κ ≤ κmax.val ∧ 1 ≤ ρ ∧
    ∀ A : ℝ, 0 < A → ∃ M L₀ : ℝ, 0 < M ∧ 0 < L₀ ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∃ ε₀ > 0, ∀ (i : W.weights),
    ∀ (e d : ℝ), 0 < e → e ≤ ε₀ → 0 < d → d ≤ 1 → A*d ≤ min (c*e) (e^2) →
    ∀ (hChart : M*d ≤ b*s.val),
    let K := {v : PhysicalChartParameter | physicalChartParameterNorm v ≤ M*d}
    let y (v : K) : DressedSourceParameter s.val b := ⟨v.val,v.property.trans hChart⟩
    let D (v : K) := physicalNativeShellChart (movingNativeChart (P.O i (y v)))
    ∀ (V : ∀ v : K, JetKernel (D v).shell.p) (B₀ : ℝ),
    let L (v : K) := (V v).localReadout (infraredScale (criticalHalfCutoff (D v)).shell 0)
    let t (v : K) := (L v).quartic.re
    let B (v : K) := sourceSampledCausalCriticalBeta (D v) (V v)
    let p (v : K) := criticalPlusQuadratic ((L v).nu, fun wi => (L v).slope wi.1 wi.2)
    (∀ n a z, Continuous (fun v => (V v).value n a z)) →
    (∀ v, (V v).normAt κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal B₀) →
    (∀ v, (V v).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0).normAt
        κ ρ (infraredScale (D v).shell 0) ≤ ENNReal.ofReal (A*d) ∧
      |t v| ≤ A*d ∧ ‖packetFourMatchingParameter (p v) - v.val‖ ≤ A*d) →
    ∃ (v : K) (x : SourceCriticalCoordinates),
      let H := sourceCriticalHistoryOfCoordinates (t v) x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D v) H.lambda)
      let z := criticalComplexScalarHistory (D v) (fun j => (H.lambda j : ℂ))
      ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c*e ∧ SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep (B v) H ∧
      L v = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
      (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
      ∀ j, 0 < R.Z j := by
  obtain ⟨S₁,e₀,c,κ₁,ρ₁,hS₁,he₀,hc,hκ₁,hκ₁max,hρ₁,hMatch⟩ :=
    physicalPacketFour_coldMatchWithLinearBound_of_trajectoryComparison_and_readoutBudgets support hsupport κmax
      hTrajectory hBrouwer
  obtain ⟨S₂,C,hS₂,hκ₂max,hCont⟩ :=
    physicalPacketFour_uniformTrialContinuity_of_initialBudgets support hsupport κmax
  let κ := max κ₁ C.κ
  let ρ := max ρ₁ C.ρ
  refine ⟨min S₁ S₂,e₀,c,κ,ρ,lt_min hS₁ hS₂,he₀,hc,hκ₁.trans_le (le_max_left _ _),
    max_le hκ₁max hκ₂max,hρ₁.trans (le_max_left _ _),?_⟩
  intro A hA
  obtain ⟨M,L₀,hM,hL₀,hMatch⟩ := hMatch A hA
  refine ⟨M,L₀,hM,hL₀,?_⟩
  intro W s b P hs
  obtain ⟨r₀,hr₀,hCont⟩ := hCont W s b P (hs.trans (min_le_right _ _))
  let N := 3*C.cS
  have hN : 0 < N := mul_pos (by norm_num) C.cS_pos
  let m := 1+c+criticalFlowHistoryDecayConstant*c+c/N
  have hDec : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hm : 0 < m := by dsimp only [m]; positivity
  refine ⟨min (min e₀ 1) (r₀/m), lt_min (lt_min he₀ one_pos) (div_pos hr₀ hm),?_⟩
  intro i e d he hemax hd hd₁ hCold hChart K y D V B₀ L t B p hCoeff hNorm hData
  have hy : Continuous y := continuous_induced_rng.mpr continuous_subtype_val
  have hK : IsCompact (K : Set PhysicalChartParameter) := matchedBulkFlow_chartBall_isCompact _
  letI parameterCompact : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hScale (v : K) : (D v).shell.dStar = movingNativeScale s := congrArg movingNativeScale
    (show (P.O i (y v)).shell.dStar = s from (P.chart i (y v)).1)
  have hScale₀ (v : K) : infraredScale (D v).shell 0 = (movingNativeScale s).val := by
    rw [infraredScale,pow_zero,div_one,hScale]
  let T (v : K) := @JetKernel.trim (jetF54SamplingKernel (D v)) _ (V v) (D v).shell 0
  let s' (v : K) := infraredScale (D v).shell 0
  have hsp (v : K) : 0 ≤ s' v := (div_pos (D v).shell.dStar.property (by positivity)).le
  have hdegree (v : K) (U : JetKernel (D v).shell.p) :
      U.normAt C.κ C.ρ (s' v) ≤ U.normAt κ ρ (s' v) :=
    packetFour_trimNorm_le_of_weights_le U (hsp v) (le_max_right _ _)
      (zero_le_one.trans C.rho_ge_one) (le_max_right _ _)
  have hOrd (v : K) : (V v).normAt C.κ C.ρ (movingNativeScale s).val ≤ ENNReal.ofReal B₀ := by
    rw [← hScale₀ v]
    exact (hdegree v (V v)).trans (hNorm v)
  have hδ : 0 ≤ A*d := mul_nonneg hA.le hd.le
  let δ := (A*d)/N
  have hNδ : N*δ = A*d := by dsimp only [δ]; field_simp
  have hTrim (v : K) : (T v).normAt C.κ C.ρ (s' v) ≤ ENNReal.ofReal (3*C.cS*δ) := by
    change _ ≤ ENNReal.ofReal (N*δ)
    rw [hNδ]
    exact (hdegree v (T v)).trans (hData v).2.1
  have hc_m : c ≤ m := by
    dsimp only [m]
    linarith only [mul_nonneg hDec hc.le, div_nonneg hc.le hN.le]
  have hr := mul_le_mul_of_nonneg_right hc_m he.le
  have hδe : δ ≤ m*e := by
    have h := div_le_div_of_nonneg_right (hCold.trans (min_le_left _ _)) hN.le
    change δ ≤ c*e/N at h
    rw [mul_div_right_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    dsimp only [m]
    linarith only [hc.le,mul_nonneg hDec hc.le]
  have htE (v : K) : |t v| + criticalFlowHistoryDecayConstant*(c*e) ≤ m*e := by
    have htv := (hData v).2.2.1.trans (hCold.trans (min_le_left _ _))
    have hLe : |t v| + criticalFlowHistoryDecayConstant*(c*e) ≤
        c*e + criticalFlowHistoryDecayConstant*(c*e) := add_le_add htv le_rfl
    refine hLe.trans ?_
    have hm' : c+criticalFlowHistoryDecayConstant*c ≤ m := by
      dsimp only [m]
      linarith only [div_nonneg hc.le hN.le]
    calc
      _ = (c+criticalFlowHistoryDecayConstant*c)*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm' he.le
  obtain ⟨hInitial,hBeta⟩ := hCont i y hy V (c*e) (m*e) δ B₀ (mul_pos hm he)
    (by rw [mul_comm]; exact (le_div_iff₀ hm).mp (hemax.trans (min_le_right _ _)))
    (mul_nonneg hc.le he.le) hr (div_nonneg hδ hN.le) hδe htE hCoeff hOrd hTrim
  apply hMatch W s b P (hs.trans (min_le_left _ _)) i e d he
    (hemax.trans ((min_le_left _ _).trans (min_le_left _ _))) hd hd₁ hCold hChart V
  · intro v
    obtain ⟨hr,hT,ht,hj⟩ := hData v
    exact ⟨hr,(packetFour_trimNorm_le_of_weights_le (T v) (hsp v) (le_max_left _ _)
      (zero_le_one.trans hρ₁) (le_max_left _ _)).trans hT,ht,hj⟩
  · exact hInitial
  · exact hBeta

/-- On a supplied member, living on the same corrected
endpoint, the outer norm pays both the continuity reserve and the
untrimmed norm. The cold zero-word estimate pays the matching-map
readouts. The ball multiplier precedes the cold amplitude and endpoint
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_uniformPhysicalMatchWithLinearBound_of_trajectoryAndOuterBudgets
    (support : ℝ) (hsupport : 0 < support) (κcap : {x : ℝ // 0 < x})
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) (hBrouwer : BrouwerFixedPointInput) :
    ∃ S c₀ κ ρ₀ : ℝ, 0 < S ∧ 0 < c₀ ∧ 0 < κ ∧ κ ≤ κcap.val ∧ 1 ≤ ρ₀ ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} (s : {u : ℝ // 0 < u}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S → s.val ≤ 1 →
    ∀ (ε : ConditionalRGDegreeParameter) (a c : {u : ℝ // 0 < u}) (ρ η c₁ cΓ : ℝ),
      ρ₀ ≤ ρ → 0 < η → 0 < c₁ → 0 < cΓ → 4*κ*Real.sqrt s.val + η ≤ a.val →
      4/ε.val ≤ c.val → 4*ρ ≤ ε.val⁻¹ →
      (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 →
      ∃ E M L₀ e₀ : ℝ, 0 < E ∧ 0 < M ∧ 0 < L₀ ∧ 0 < e₀ ∧
      ∀ i : W.weights,
      ∀ {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
        {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (sites : ℕ ≃ HexCoord)
        (e d X : ℝ), 0 < e → e ≤ e₀ → 0 < d → d ≤ 1 → 0 ≤ X →
        E*d ≤ min (c₀*e) (e^2) → M*d ≤ b*s.val →
        let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
        let L := 6*(2*ρ)^2+(2*ρ)^4
        (c₁/cΓ)*X ≤ 1 → (c₁/cΓ)*((A+L*M)*d) ≤ 1 → (A+L*M)^2*d ≤ 1 →
        ∀ hMark : ∀ y, firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d,
        let U (y : DressedSourceParameter s.val b) :=
          physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top)
        (∀ I, Continuous fun y => movingFirstStepSignedKernel Q (P.K i) P.packingSize
          (P.packing i) 1 sites y I) →
        (∀ y, (U y).normAt (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X) →
        (∀ y, JetKernelTreeShellControl (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y)))
          (2*κ) (infraredScale (P.O i y).shell 0) c₁ cΓ) →
        ∃ (y : DressedSourceParameter s.val b) (x : SourceCriticalCoordinates),
          let O := P.O i y
          let G := physicalNativeShellChart (movingNativeChart O)
          let V := physicalNativeUVBulkKernel O (U y)
          let C := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
          let H := sourceCriticalHistoryOfCoordinates C.quartic.re x
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
          let z := criticalComplexScalarHistory G (fun j => (H.lambda j : ℂ))
          physicalChartParameterNorm y.val ≤ M*d ∧ ‖x‖ ≤ L₀*d ∧ ‖x‖ ≤ c₀*e ∧
          V.PhysicalReal ∧ SourceCriticalHistoryReal H ∧
          SourceCriticalForwardStep (sourceSampledCausalCriticalBeta G V) H ∧
          C = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
          (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
          ∀ j, 0 < R.Z j := by
  obtain ⟨κ₁,hκ₁,hData⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {x : ℝ // 0 < x} := ⟨min κ₁ κcap.val,lt_min hκ₁ κcap.property⟩
  obtain ⟨S,_,c₀,κ,ρ₀,hS,_,hc₀,hκ,hκmax,hρ₀,hMatch⟩ :=
    physicalPacketFour_uniformMatchWithLinearBound_of_trajectoryComparison_and_endpointBudgets support hsupport κmax hTrajectory hBrouwer
  refine ⟨S,c₀,κ,ρ₀,hS,hc₀,hκ,hκmax.trans (min_le_right _ _),hρ₀,?_⟩
  intro W s b P hs hs₁ ε a c ρ η c₁ cΓ hρ hη h₁ hΓ hSpace hDegree hρDegree hGram
  have hρ₁ := hρ₀.trans hρ
  have hρPos : 0 < ρ := zero_lt_one.trans_le hρ₁
  have hρ₂ : 2*ρ ≤ ε.val⁻¹ := (show 2*ρ ≤ 4*ρ by linarith).trans hρDegree
  obtain ⟨E,hE,hData⟩ := hData ⟨κ,hκ⟩ (hκmax.trans (min_le_left _ _)) s ρ η c₁ cΓ hρ₁ hη h₁ hΓ
  obtain ⟨M,L₀,hM,hL₀,hMatch⟩ := hMatch E hE
  obtain ⟨e₀,he₀,hMatch⟩ := hMatch W s b P hs
  refine ⟨E,M,L₀,e₀,hE,hM,hL₀,he₀,?_⟩
  intro i Ξ _ D β hβ ξ hξ Q sites e d X he he₀ hd hd₁ hX hCold hBall A L hSmall hColdSmall hColdBranch
    hMark U hSigned hU hShell
  let Y := DressedSourceParameter s.val b
  let G (y : Y) := physicalNativeShellChart (movingNativeChart (P.O i y))
  let V (y : Y) := physicalNativeUVBulkKernel (P.O i y) (U y)
  have hScale (y : Y) : infraredScale (P.O i y).shell 0 = s.val := by
    rw [infraredScale,pow_zero,div_one,(P.chart i y).1] <;> rfl
  have hShell' (y : Y) : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) (2*κ) s.val c₁ cΓ :=
    (hScale y) ▸ hShell y
  have hGram' : 1 / Real.sqrt 2 + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    exact hGram
  have hCoeffs := physicalPacketFour_correctedEndpoint_continuous_of_outerCoefficients P i U
    (by positivity : 0 < 2*κ) (by positivity : 0 < 2*ρ) h₁.le hΓ hX hSmall hGram'
    (fun y => by rw [← mul_assoc,show (2 : ℝ)*2 = 4 by norm_num]; exact hU y) hShell'
    (physicalPacketFour_outerInput_continuous_of_signedCoefficients Q P i sites a c
      (fun y => (hMark y).trans_lt ENNReal.ofReal_lt_top) hSigned)
  let X' := (6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*X
  have hOrd (y : Y) : (V y).normAt κ ρ₀ (infraredScale (G y).shell 0) ≤ ENNReal.ofReal X' := by
    have hU' : (U y).normAt (2*κ) (2*ρ) (infraredScale (P.O i y).shell 0) ≤ ENNReal.ofReal X := by
      rw [hScale y]
      exact (packetFour_trimNorm_le_of_weights_le (U y) s.property.le le_rfl
        (by positivity : 0 ≤ 2*ρ) (by linarith : 2*ρ ≤ 4*ρ)).trans (hU y)
    have hV := physicalNativeUVBulkKernel_normAt_le_of_outerNorm (P.O i y) (U y) (hShell y)
      (by positivity : 0 < 2*ρ) hGram hX hU' hSmall
    exact (packetFour_trimNorm_le_of_weights_le (V y)
      (div_pos (G y).shell.dStar.property (by positivity)).le (by linarith : κ ≤ 2*κ)
      (zero_le_one.trans hρ₀) (hρ.trans (by linarith))).trans hV
  let K := {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ M*d}
  let y (v : K) : Y := ⟨v.val,v.property.trans hBall⟩
  have hCont : Continuous y := continuous_induced_rng.mpr continuous_subtype_val
  have hData' (v : K) := hData Q P i (y v) sites ε a c hs₁ hSpace hDegree hρ₂ hGram
    M d hM.le hd.le ((physicalChartParameter_norm_le_chartNorm v.val).trans v.property)
    hColdSmall hColdBranch (hShell (y v)) (hMark (y v))
  have hData'' (v : K) :
      (V (y v)).PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel (G (y v))) _ (V (y v)) (G (y v)).shell 0).normAt κ ρ₀
        (infraredScale (G (y v)).shell 0) ≤ ENNReal.ofReal (E*d) ∧
      |((V (y v)).localReadout (infraredScale (criticalHalfCutoff (G (y v))).shell 0)).quartic.re| ≤ E*d ∧
      ‖packetFourMatchingParameter (criticalPlusQuadratic
        (((V (y v)).localReadout (infraredScale (criticalHalfCutoff (G (y v))).shell 0)).nu,
          fun wi => ((V (y v)).localReadout (infraredScale (criticalHalfCutoff (G (y v))).shell 0)).slope wi.1 wi.2)) -
        v.val‖ ≤ E*d := by
    obtain ⟨hReal,hTrim,ht,hJets⟩ := hData' v
    have hsₙ : 0 ≤ infraredScale (G (y v)).shell 0 := (div_pos (G (y v)).shell.dStar.property (by positivity)).le
    refine ⟨hReal,?_,ht,hJets⟩
    exact (packetFour_trimNorm_le_of_weights_le _ hsₙ le_rfl (zero_le_one.trans hρ₀) hρ).trans hTrim
  obtain ⟨v,x,hMatch⟩ := hMatch i e d he he₀ hd hd₁ hCold hBall (fun v => V (y v)) X'
    (fun n l z => (hCoeffs n l z).comp hCont) (fun v => hOrd (y v)) hData''
  exact ⟨y v,x,v.property,hMatch.1,hMatch.2.1,(hData' v).1,hMatch.2.2⟩

/-- The physical selection and Brouwer match give the original and sampled
actions on the very same endpoint. The strong ordinary norm, zero-shell
 trim, and real-shell estimates are paid before comparing the actions.
The cutoff and degree weight precede temperature, and the comparison
holds at every depth. The same history has initial and limiting quartic
bounds linear in the cold amplitude, with the constants and the
temperature threshold uniform over the weights
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_selectedOriginalComparisonWithQuarticBound_of_externalInputs_and_trajectoryComparison
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput) :
    ∃ support > 0, PhysicalPacketFourTrajectoryComparison support →
    ∀ cap : ℝ, 0 < cap →
    ∃ (ε : ConditionalRGDegreeParameter) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (a : {x : ℝ // 0 < x}) (B q : ℝ),
      s.val ≤ cap ∧ 0 < B ∧ 0 < q ∧ ∃ M e A₄ Bₓ C₄ : ℝ, 0 < M ∧ 0 < e ∧ 0 < A₄ ∧ 0 < Bₓ ∧ 0 < C₄ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ hβ : β ∈ D.betaRange, ∀ t : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ t.val
            (coefficientRgSlopeMemSlice F.range t.property β))
          let c : {u : ℝ // 0 < u} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
          let d := coefficientRgMovingScale B q β
          ∀ (i : W.weights) (sites : ℕ ≃ HexCoord), ∃ (y : DressedSourceParameter s.val b)
            (hMark : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
              (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d) (x : SourceCriticalCoordinates),
            let O := P.O i y
            let A := movingNativeChart O
            let G := physicalNativeShellChart A
            let V := physicalNativeUVBulkKernel O
              (physicalT2OuterInput Q P i y sites a c (hMark.trans_lt ENNReal.ofReal_lt_top))
            let C := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
            let H := sourceCriticalHistoryOfCoordinates C.quartic.re x
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
            let z := criticalComplexScalarHistory G (fun j => (H.lambda j : ℂ))
            |C.quartic.re| ≤ A₄*d ∧ ‖x.2.2‖ ≤ Bₓ*d ∧
            |criticalHistoryQuarticLimit C.quartic.re x.2.2| ≤ C₄*d ∧
            physicalChartParameterNorm y.val ≤ M*d ∧ V.PhysicalReal ∧ SourceCriticalHistoryReal H ∧
            SourceCriticalForwardStep (sourceSampledCausalCriticalBeta G V) H ∧
            C = (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j+1) : ℂ))).localCoefficients 0 ∧
            (∀ j, z j = (R.z j : ℂ) ∧ ‖z j‖ < e ∧ ‖z j‖ < 1/96 ∧ 1 + z j ≠ 0) ∧
            (∀ j, 0 < R.Z j) ∧
            ∀ j, Quotient.mk (sourceRGActionSetoid G j) (PhysicalT2BulkHistory.normalized A V j) =
              coefficientRgSampledIntegratedAction G
                (criticalCausalShells (criticalHalfCutoff G)
                  (criticalMatchingShell (criticalHalfCutoff G) (adaptedInfraredCutoff G 0) false)
                  R.z R.Z false)
                (criticalOuterHistory (sourceCriticalPrescribedHistory H
                  (fun k => 1 + (R.z (k+1) : ℂ)))) V j := by
  obtain ⟨support,κ₀,hSupport,hκ₀,hSelect⟩ := physicalPacketFour_coldSelection_of_externalInputs
    F hF W hexistence hparity hbulk
  refine ⟨support,hSupport,fun hTrajectory cap hcap => ?_⟩
  obtain ⟨T,κc,c₁,cΓ,_,_,_,_,hT,hκc,h₁,hΓ,_,_,_,_,hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  obtain ⟨κRead,hκRead,hColdRead⟩ := physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets
  let κmax : {u : ℝ // 0 < u} := ⟨min (min κ₀ (κc/2)) κRead,
    lt_min (lt_min hκ₀ (half_pos hκc)) hκRead⟩
  obtain ⟨S,c₀,κ,ρ₀,hS,hc₀,hκ,hκmax,hρ₀,hMatch⟩ :=
    physicalPacketFour_uniformPhysicalMatchWithLinearBound_of_trajectoryAndOuterBudgets support hSupport κmax hTrajectory hBrouwer
  obtain ⟨Ssh,eSh,κsh,c₁sh,cΓsh,hSsh,heSh,hκsh,h₁sh,hΓsh,hShellMatched⟩ :=
    physicalPacketFour_matchedShells_of_supportBound support hSupport
  obtain ⟨κcalc,hκcalc,hChoose⟩ :=
    @jetFlow_choose_calculus_constants TiltedIsing.Impl.Transfer.lastMode_commonF54SamplingKernel
  let κcmp : {u : ℝ // 0 < u} := ⟨min (min κ κcalc) (κsh/2),
    lt_min (lt_min hκ hκcalc) (half_pos hκsh)⟩
  obtain ⟨Ccmp,hCmpκ,hCmp₁,hCmpΓ,hCalc⟩ := hChoose κcmp
    ((min_le_left _ _).trans (min_le_right _ _)) c₁sh cΓsh h₁sh hΓsh
  obtain ⟨rCmp,hrCmp,hCompare⟩ := physicalPacketFour_uniformOriginalComparison_of_matchedBudgets Ccmp hCalc
  have hCmpκMatch : Ccmp.κ ≤ κ := hCmpκ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCmpκShell : Ccmp.κ ≤ κsh/2 := hCmpκ.le.trans (min_le_right _ _)
  have hSqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hStrongκ : Real.sqrt 2 * Ccmp.κ ≤ 2*κ :=
    mul_le_mul hSqrt hCmpκMatch Ccmp.κ_pos.le (by norm_num)
  have hStrongκShell : Real.sqrt 2 * Ccmp.κ ≤ κsh :=
    (mul_le_mul_of_nonneg_right hSqrt Ccmp.κ_pos.le).trans (by linarith only [hCmpκShell])
  let ρ := max ρ₀ (max Ccmp.ρ (1+16*Real.sqrt cΓ))
  have hCmpρ : Ccmp.ρ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρ : 0 < ρ := zero_lt_one.trans_le (hρ₀.trans (le_max_left _ _))
  let ε : ConditionalRGDegreeParameter := ⟨(1+4*ρ)⁻¹,inv_pos.mpr (by positivity),
    inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hερ : 4*ρ ≤ ε.val⁻¹ := by dsimp only [ε]; rw [inv_inv]; linarith
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val,div_pos (by norm_num) ε.property.1⟩
  have hc : 4/ε.val ≤ c.val := div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hGram : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 := by
    have hh : 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1/8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*ρ)]
      linarith [show 1+16*Real.sqrt cΓ ≤ ρ from (le_max_right _ _).trans (le_max_right _ _)]
    have h := jetSharp_normalization_reserve 1 (by simp)
    simp only [norm_one,mul_one] at h
    linarith
  let X := cΓ/(2*c₁)
  have hX : 0 < X := div_pos hΓ (by positivity)
  have hSmall : (c₁/cΓ)*X ≤ 1 := by
    have h : (c₁/cΓ)*X = 1/2 := by dsimp only [X]; field_simp
    rw [h]; norm_num
  let L₄ := 6*(4*ρ)^2+(4*ρ)^4
  have hL₄ : 0 < L₄ := by dsimp only [L₄]; positivity
  let bCap := X/(2*L₄)
  have hbCap : 0 < bCap := div_pos hX (by positivity)
  obtain ⟨s,b,P,pressure,a,B,q,hs,hs₁,hb,hB,hq,hSpace,hMarked⟩ :=
    hSelect ε (min cap (min S (min T Ssh))) bCap (lt_min hcap (lt_min hS (lt_min hT hSsh))) hbCap
  have hsS := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsRest := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsT := hsRest.trans (min_le_left _ _)
  have hsSh := hsRest.trans (min_le_right _ _)
  let η := a.val/2
  have hη : 0 < η := half_pos a.property
  have hκ₀' : κ ≤ κ₀ := hκmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hSpace' : 4*κ*Real.sqrt s.val + η ≤ a.val := by
    exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ₀' (by norm_num))
      (Real.sqrt_nonneg _)) le_rfl).trans hSpace
  have hComp : L₄*(b*s.val) ≤ X/2 := by
    have hh : b*s.val ≤ bCap := (mul_le_of_le_one_right P.hb.le hs₁).trans hb
    refine (mul_le_mul_of_nonneg_left hh hL₄.le).trans_eq ?_
    dsimp only [bCap]; field_simp
  have hOuter := physicalVacuumFirstChange_outerNormCap_of_markedNorm ε ⟨2*κ,by positivity⟩ c
    s.val b η (4*ρ) X B q s.property hs₁ P.hb.le hη (by positivity) hερ hc hX hB.le hq hComp
  have hSigned := physicalPacketFour_signedFirstStep_continuous_of_pressure F.D P pressure hexistence hparity
  have hShell (i : W.weights) (y : DressedSourceParameter s.val b) :=
    ((hPair i.val (P.fast i) rfl ((P.support_eq i).le) hsT y (P.O i y) (P.chart i y)).1.1).some
  have hShrink (i : W.weights) (y : DressedSourceParameter s.val b) :=
    (hShell i y).shrinkSpatialExponent (show 0 ≤ 2*κ by positivity)
      (by have h := hκmax.trans ((min_le_left _ _).trans (min_le_right κ₀ (κc/2))); linarith)
  refine ⟨ε,s,b,P,a,B,q,hs.trans (min_le_left _ _),hB,hq,?_⟩
  obtain ⟨E,M,L₀,e₀,hE,hM,hL₀,he₀,hMatch⟩ := hMatch s b P hsS hs₁ ε a c ρ η c₁ cΓ
    (le_max_left _ _) hη h₁ hΓ hSpace' hc hερ hGram
  obtain ⟨Eread,hEread,hRead⟩ := hColdRead ⟨κ,hκ⟩ (hκmax.trans (min_le_right _ _))
    s ρ η c₁ cΓ (hρ₀.trans (le_max_left _ _)) hη h₁ hΓ
  have hDecay : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  let m := 1+c₀+criticalFlowHistoryDecayConstant*c₀
  have hm : 0 < m := by dsimp only [m]; positivity
  let e := min e₀ (min rCmp eSh / m)
  have he : 0 < e := lt_min he₀ (div_pos (lt_min hrCmp heSh) hm)
  let u := m*e
  have hUcap : u ≤ min rCmp eSh := by
    change m*e ≤ min rCmp eSh
    rw [mul_comm m e]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  have heu : e ≤ u := by
    apply le_mul_of_one_le_left he.le
    dsimp only [m]
    linarith only [hc₀.le,mul_nonneg hDecay hc₀.le]
  let C₄ := Eread + criticalFlowHistoryDecayConstant * L₀
  have hC₄ : 0 < C₄ := by dsimp only [C₄]; positivity
  refine ⟨M,e,Eread,L₀,C₄,hM,he,hEread,hL₀,hC₄,?_⟩
  let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
  let L := 6*(2*ρ)^2+(2*ρ)^4
  let N := max 1 (A+L*M)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hAL : 0 ≤ A+L*M := by dsimp only [A,L]; positivity
  let r := min 1 (min ((min (c₀*e) (e^2))/E) (min (b*s.val/M) (min (X/N) (1/N^2))))
  have hr : 0 < r := lt_min one_pos (lt_min (div_pos (lt_min (mul_pos hc₀ he) (by positivity)) hE)
    (lt_min (div_pos (mul_pos P.hb s.property) hM) (lt_min (div_pos hX hN) (by positivity))))
  have hEventually := (tendsto_order.1 (firstBulkRate_tendsto_zero B q hq)).2 r hr
  let Ord := (6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*(A+L*M)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hOrd : 0 < Ord := by dsimp only [Ord,A,L]; positivity
  let δden := 3*Ccmp.cS
  have hδden : 0 < δden := mul_pos (by norm_num) Ccmp.cS_pos
  let rRead := min (e/Eread) (min (e/Ord) (δden*e/Eread))
  have hrRead : 0 < rRead := lt_min (div_pos he hEread)
    (lt_min (div_pos he hOrd) (div_pos (mul_pos hδden he) hEread))
  have hReadEventually := (tendsto_order.1 (firstBulkRate_tendsto_zero B q hq)).2 rRead hrRead
  filter_upwards [hMarked,hOuter,hSigned,hEventually,hReadEventually] with
    β hMarkedβ hOuterβ hSignedβ hDsmall hReadSmall
  intro D
  obtain ⟨_,hMarkedβ⟩ := hMarkedβ
  intro hβ t Q c' d i sites
  have hd : 0 < d := by dsimp only [d,coefficientRgMovingScale]; positivity
  have hle : d ≤ r := hDsmall.le
  have hd₁ : d ≤ 1 := hle.trans (min_le_left _ _)
  have hECold : E*d ≤ min (c₀*e) (e^2) := by
    have h := (le_div_iff₀ hE).mp (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [mul_comm] at h
  have hdTail := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBall : M*d ≤ b*s.val := by
    have h := (le_div_iff₀ hM).mp (hle.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    rwa [mul_comm] at h
  have hNCold : N*d ≤ X := by
    have h := (le_div_iff₀ hN).mp (hdTail.trans (min_le_left _ _))
    rwa [mul_comm] at h
  have hNBranch : (A+L*M)^2*d ≤ 1 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hN)).mp (hdTail.trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAL (le_max_right _ _) 2) hd.le).trans
      (by rwa [mul_comm] at h)
  have hStrong : (c₁/cΓ)*((A+L*M)*d) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le).trans hNCold)
      (div_nonneg h₁.le hΓ.le)).trans hSmall
  have hMark (y : DressedSourceParameter s.val b) : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d :=
    hMarkedβ t i y sites
  have hOuterBound (y : DressedSourceParameter s.val b) :
      (physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top)).normAt
        (2*κ) (4*ρ) s.val ≤ ENNReal.ofReal X := by
    have hWidth : 2*(2*κ)*Real.sqrt s.val + η ≤ a.val := by
      rw [show 2*(2*κ) = 4*κ by ring]
      exact hSpace'
    obtain ⟨hp,hK,hU⟩ := hOuterβ Q P.packingSize (P.packing i) sites (P.K i) y (P.O i y)
      a (congrArg Subtype.val (P.chart i y).1) hWidth (hMark y)
    change (coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
        (movingNativeScale (P.O i y).shell.dStar) (P.O i y).shell.p hp hK).toJetKernel
      (P.O i y).shell.dStar.val y.val).normAt (2*κ) (4*ρ) s.val ≤ _
    have hOScale : (P.O i y).shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
    rw [hOScale]
    exact hU
  obtain ⟨y,x,hy,hLinear,hx,hV,hH,hForward,hInit,hRatio,hZ⟩ := hMatch i Q sites e d X he (min_le_left _ _) hd hd₁ hX.le
    hECold hBall hSmall hStrong hNBranch hMark
    (fun I => hSignedβ hβ t.val (coefficientRgSlopeMemSlice F.range t.property β) Q i sites I)
    hOuterBound (hShrink i)
  let O := P.O i y
  let N := movingNativeChart O
  let G := physicalNativeShellChart N
  let V := physicalNativeUVBulkKernel O
    (physicalT2OuterInput Q P i y sites a c ((hMark y).trans_lt ENNReal.ofReal_lt_top))
  let J := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
  let H := sourceCriticalHistoryOfCoordinates J.quartic.re x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet G H.lambda)
  let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
  let g := criticalCausalShells (criticalHalfCutoff G)
    (criticalMatchingShell (criticalHalfCutoff G) (adaptedInfraredCutoff G 0) false) R.z R.Z false
  have hyNorm : ‖y.val‖ ≤ M*d := (physicalChartParameter_norm_le_chartNorm y.val).trans hy
  have hRead' := hRead Q P i y sites ε a c hs₁ hSpace' hc
    ((show 2*ρ ≤ 4*ρ by linarith).trans hερ) hGram M d hM.le hd.le hyNorm
    hStrong hNBranch (hShrink i y) (hMark y)
  obtain ⟨_, hTrim, ht, _⟩ := hRead'
  have hVOrd := physicalPacketFour_coldOrdinary_of_markedAndChartBudget Q P i y sites ε a c
    ⟨2*κ,by positivity⟩ hs₁ hη
    (by rw [show 2*(2*κ) = 4*κ by ring]; exact hSpace') hc
    (by positivity : 0 < 2*ρ) ((show 2*ρ ≤ 4*ρ by linarith).trans hερ)
    hM.le hd.le hyNorm hGram (hMark y) (hShrink i y) hStrong
  have hScale : 0 ≤ infraredScale G.shell 0 :=
    (div_pos G.shell.dStar.property (by positivity)).le
  have hρnonneg : 0 ≤ Ccmp.ρ := zero_le_one.trans Ccmp.rho_ge_one
  have hδsmall : Eread*d ≤ δden*e := by
    rw [mul_comm Eread d]
    exact (le_div_iff₀ hEread).mp (hReadSmall.le.trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let δ := Eread*d/δden
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg hEread.le hd.le) hδden.le
  have hδu : δ ≤ u := ((div_le_iff₀ hδden).mpr (by rwa [mul_comm e δden])).trans heu
  have hδeq : δden*δ = Eread*d := by dsimp only [δ]; field_simp
  have hTrimCmp : (@JetKernel.trim (jetF54SamplingKernel G) _ V G.shell 0).normAt
      Ccmp.κ Ccmp.ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal (3*Ccmp.cS*δ) := by
    change _ ≤ ENNReal.ofReal (δden*δ)
    rw [hδeq]
    exact (packetFour_trimNorm_le_of_weights_le _ hScale hCmpκMatch hρnonneg hCmpρ).trans hTrim
  have hOrdSmall : Ord*d ≤ e := by
    rw [mul_comm Ord d]
    exact (le_div_iff₀ hOrd).mp (hReadSmall.le.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hOrdCmp : V.normAt (Real.sqrt 2 * Ccmp.κ) Ccmp.ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal u :=
    (packetFour_trimNorm_le_of_weights_le _ hScale hStrongκ hρnonneg
      (hCmpρ.trans (show ρ ≤ 2*ρ by linarith))).trans
      (hVOrd.trans (ENNReal.ofReal_le_ofReal (hOrdSmall.trans heu)))
  have hQuartic : |J.quartic.re| ≤ e := by
    apply ht.trans
    rw [mul_comm Eread d]
    exact (le_div_iff₀ hEread).mp (hReadSmall.le.trans (min_le_left _ _))
  have hcu : c₀*e ≤ u := by
    apply mul_le_mul_of_nonneg_right _ he.le
    dsimp only [m]
    linarith only [mul_nonneg hDecay hc₀.le]
  have hHSmall : SourceCriticalHistorySmall H u (c₀*e) :=
    sourceCriticalHistorySmall_of_coordinates (mul_nonneg hc₀.le he.le) hcu
      (calc
        _ ≤ e + criticalFlowHistoryDecayConstant * (c₀*e) := add_le_add hQuartic le_rfl
        _ ≤ u := by dsimp only [u,m]; nlinarith only [mul_nonneg hc₀.le he.le]) x hx
  have hLocal j := packetFour_historyLocal_le H ζ (mul_nonneg hc₀.le he.le) hHSmall j
  have hRatioBound (j : ℕ) : |R.z j| ≤ e := by
    simpa only [(hRatio j).1, Complex.norm_real, Real.norm_eq_abs] using (hRatio j).2.1.le
  have hDiv (j : ℕ) : ‖ζ j - 1‖ ≤ u := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using
      (hRatioBound (j+1)).trans heu
  have hShellAt (j : ℕ) : SourceRGShellBounds G j κsh c₁sh cΓsh (g j) :=
    hShellMatched W s b P hsSh i y R.z R.z_zero
      (fun k => (hRatioBound k).trans (heu.trans (hUcap.trans (min_le_right _ _)))) j
  have hShrinkShell (j : ℕ) (w : ℝ) (hw : 0 ≤ w) (hws : w ≤ κsh) :
      SourceRGShellBounds G j w Ccmp.c₁ Ccmp.cΓ (g j) := by
    rw [hCmp₁,hCmpΓ]
    obtain ⟨⟨hSupport,⟨hTree⟩⟩,hSmooth⟩ := hShellAt j
    exact ⟨⟨hSupport,⟨hTree.shrinkSpatialExponent hw hws⟩⟩,hSmooth⟩
  have hCoord : ‖x.2.2‖ ≤ L₀*d := (norm_snd_le _).trans ((norm_snd_le _).trans hLinear)
  have hLimit : |criticalHistoryQuarticLimit J.quartic.re x.2.2| ≤ C₄*d := by
    let t := J.quartic.re
    let ℓ := criticalHistoryQuarticLimit t x.2.2
    calc
      |ℓ| ≤ |ℓ-t| + |t| := by simpa only [sub_add_cancel] using abs_add_le (ℓ-t) t
      _ ≤ criticalFlowHistoryDecayConstant * (L₀*d) + Eread*d :=
        add_le_add ((criticalHistoryQuarticLimit_sub_initial_le t x.2.2).trans
          (mul_le_mul_of_nonneg_left hCoord hDecay)) ht
      _ = C₄*d := by dsimp only [C₄]; ring
  refine ⟨y,hMark y,x,ht,hCoord,hLimit,hy,hV,hH,hForward,hInit,hRatio,hZ,?_⟩
  exact hCompare N V H hV hH hForward u δ hδ hδu (hUcap.trans (min_le_left _ _))
    hOrdCmp hTrimCmp hInit (fun j => (hRatio j).1) hDiv hLocal
    (fun j => hShrinkShell j Ccmp.κ Ccmp.κ_pos.le
      (hCmpκShell.trans (half_le_self hκsh.le)))
    (hShrinkShell 0 (Real.sqrt 2 * Ccmp.κ) (by positivity [Ccmp.κ_pos]) hStrongκShell)

end TiltedIsing.Impl.RG.Packet3
