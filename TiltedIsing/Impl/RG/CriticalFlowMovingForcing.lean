-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMovingChart
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CriticalFlowNativeReference
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import Mathlib.Tactic

/-! # Continuity of the selected member's prescribed native histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 TiltedIsing.Impl.Transfer
open scoped ENNReal

private theorem packetFour_historyBall_norm_le {r : ℝ} (x : CoefficientRgHistoryCoordinateBall r) :
    ‖coefficientRgHistoryOfCoordinateBall x‖ ≤ r := by
  change max _ (max _ _) ≤ _
  refine max_le (lp.norm_le_of_forall_le' r fun j => ?_)
    (max_le (lp.norm_le_of_forall_le' r fun j => ?_) (lp.norm_le_of_forall_le' r fun j => ?_))
  · exact (norm_fst_le _).trans (coefficientRgHistoryCoordinateBall_entry_le x j)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le x j)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (coefficientRgHistoryCoordinateBall_entry_le x j)

private theorem packetFour_historyLocal_le
    (H : SourceCriticalHistory) (ζ : ℕ → ℂ) {ε r : ℝ} (hr : 0 ≤ r)
    (h : SourceCriticalHistorySmall H ε r) (k : ℕ) :
    ((criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)).localCoefficients k).magnitude ≤ ε := by
  have hε : 0 ≤ ε := hr.trans h.2.2.2
  have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
    (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
  have hq : ‖H.q k‖ ≤ r := by
    have hi := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖H.q i‖)) k).trans h.2.1
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans ((ENNReal.ofReal_le_ofReal_iff hr).mp hi)
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (H.q k).1 w / 2), (fun w i => (H.q k).2 (w, i)), (H.lambda k : ℂ))).trans
  change max ‖fun w => (H.q k).1 w / 2‖
    (max ‖fun w i => (H.q k).2 (w, i)‖ ‖(H.lambda k : ℂ)‖) ≤ ε
  refine max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => (pi_norm_le_iff_of_nonneg hε).mpr fun a => ?_) ?_)
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (hq.trans h.2.2.2)))
  · exact (norm_le_pi_norm _ (w, a)).trans ((norm_snd_le _).trans (hq.trans h.2.2.2))
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using h.1 k

/-- Joint continuity of each actual native forcing coordinate follows by
applying the sampled recursion to the corrected endpoint with its
ordinary norm and trim reserves. The auxiliary radius precedes the
trial history and depth (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem physicalPacketFour_nativeForcing_continuous_of_trialBudgets
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
    s.val ≤ S → ∀ i : W.weights,
    let Y := DressedSourceParameter s.val b
    let D (y : Y) := physicalNativeShellChart (movingNativeChart (P.O i y))
    let sh := movingNativeScale s
    ∃ εmax > 0, ∀ {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z],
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
  obtain ⟨S₂, _, CR, hS₂, _, hCR, hRShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W s b P hs i Y D sh
  obtain ⟨hp, hA, _, hL, hD⟩ := physicalPacketFour_outerChart_continuous P i
  let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
  let compactParameter : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  have hS (y : Y) : (D y).shell.dStar = sh :=
    congrArg movingNativeScale (show (P.O i y).shell.dStar = s from (P.chart i y).1)
  have hOps := coefficientRgSampledChartOperators_continuous_of_joint D hA
  obtain ⟨v, _, hInv⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set Y).Nonempty from ⟨y₀, Set.mem_univ _⟩) hOps.2.norm.continuousOn
  have hKinetic : Continuous (fun y : Y => linearDispersion (D y).shell 0 (jetMomentumBasis 0)) :=
    (hL 0).comp (continuous_id.prodMk continuous_const)
  obtain ⟨e₂, he₂, hScalar⟩ := coefficientRgSampledCanonicalNormalization_continuous_families_of_compactChart
    D y₀ (fun y => (hS y).trans (hS y₀).symm) (fun _ => rfl) hOps.1 hKinetic CR hCR
    (fun y => (hRShell W s b P (hs.trans (min_le_right _ _)) i y).2)
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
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
  obtain ⟨hzc, hZc⟩ := hScalar y hy (fun u => (H u).lambda) hl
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

end TiltedIsing.Impl.RG.Packet3
