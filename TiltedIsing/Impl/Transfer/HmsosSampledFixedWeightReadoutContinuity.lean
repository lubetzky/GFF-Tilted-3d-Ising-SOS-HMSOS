-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightChart
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
import TiltedIsing.Impl.RG.CoefficientRgSampledFibreScalarContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import Mathlib.Tactic

/-! # A shared sampled readout radius for the ordinary matching branch -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG Set
open scoped ENNReal

private theorem extendReadoutHistory_norm_le {j : ℕ}
    (u : Fin (j + 1) → CoefficientRgHistoryEntry) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, ‖u i‖ ≤ r) : ‖hmsosSampledExtendReadoutHistory u‖ ≤ r := by
  let entry (k : ℕ) : CoefficientRgHistoryEntry := if hk : k < j + 1 then u ⟨k, hk⟩ else 0
  have h (k : ℕ) : ‖entry k‖ ≤ r := by
    dsimp only [entry]
    split
    · exact hu _
    · simpa only [norm_zero] using hr
  let x := hmsosSampledExtendReadoutHistory u
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) ≤ r
  refine max_le (lp.norm_le_of_forall_le' r fun k => (norm_fst_le _).trans (h k))
    (max_le (lp.norm_le_of_forall_le' r fun k => ((norm_fst_le _).trans (norm_snd_le _)).trans (h k))
      (lp.norm_le_of_forall_le' r fun k => ((norm_snd_le _).trans (norm_snd_le _)).trans (h k)))

private theorem outerHistory_magnitude_le_of_small
    (H : SourceCriticalHistory) (ζ : ℕ → ℂ) {ε r : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : SourceCriticalHistorySmall H ε r) (k : ℕ) :
    ((criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)).localCoefficients k).magnitude ≤ ε := by
  have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
    (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
  have hq : ‖H.q k‖ ≤ r := by
    have h' := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖H.q i‖)) k).trans h.2.1
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans ((ENNReal.ofReal_le_ofReal_iff hr).mp h')
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (H.q k).1 w / 2), (fun w i => (H.q k).2 (w, i)), (H.lambda k : ℂ))).trans
  change max ‖fun w => (H.q k).1 w / 2‖
    (max ‖fun w i => (H.q k).2 (w, i)‖ ‖(H.lambda k : ℂ)‖) ≤ ε
  refine max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hε).mpr fun w => (pi_norm_le_iff_of_nonneg hε).mpr fun i => ?_) ?_)
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (hq.trans h.2.2.2)))
  · exact (norm_le_pi_norm _ (w, i)).trans ((norm_snd_le _).trans (hq.trans h.2.2.2))
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using h.1 k

/-- Common reference determinant and first kinetic row reserves give the
same activity radius for the signed readout on the selected first step at
every fixed weight. The sampled forcing is continuous on each physical
parameter ball times the finite history prefix (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem hmsosSampledFixedWeightReadouts_of_seedNorm_and_shellBounds
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hChart : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
    (hScaleπ : S.constants.scale < Real.pi)
    (C CR : JetFlowConstants)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hCR : @JetFlowCalculusBounds coefficientRgReferenceSampler CR)
    {d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hKinetic : ∀ w y, m ≤ ‖linearDispersion (D w y).shell 0 (jetMomentumBasis 0)‖)
    (hDet : ∀ w y, d ≤ |LinearMap.det (D w y).A.toLinearEquiv.toLinearMap|)
    (hRef : ∀ w y (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (D w y) k CR.κ CR.c₁ CR.cΓ (criticalComplexShells (D w y) z true k))
    {G : ℝ} (hG : 0 ≤ G) (hCap : G * S.s.val ≤ 1 / 8)
    (hTaylor : ∀ w y k ν q, q ∈ adaptedInfraredMomentumAnnulus (D w y) k →
      ‖localDispersion (D w y).shell ν q - linearDispersion (D w y).shell ν q‖ ≤
        G * infraredScale (D w y).shell k ^ 2) :
    HmsosSampledFixedWeightReadouts S D C := by
  classical
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨1, one_pos, fun w => (hW.false w).elim⟩
  obtain ⟨w₀⟩ := hW
  let Y (w : W) := DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar
  let y₀ (w : W) : Y w := ⟨0, by
    simpa [physicalChartParameterNorm] using
      (mul_nonneg (S.exactZero w).bStar_pos.le (S.exactZero w).s₀.property.le)⟩
  have hGeom (w : W) := S.fixedWeightChart_continuous_of_physicalChart w hScaleπ (D w) (hChart w)
  have hOperators (w : W) := coefficientRgSampledChartOperators_continuous_of_joint
    (D w) (hGeom w).2.1
  have hScale (w : W) (y : Y w) : (D w y).shell.dStar = S.s :=
    (hChart w y).1.trans (S.s_eq w)
  have hProfile (w : W) (y : Y w) : (D w y).shell.chi = honeycombShellCutoff := by
    rw [funext (hChart w y).2.2.2.2.2]
    change (S.exactZero w).source.chart.chi = _
    rw [S.chart_eq w]
    rfl
  obtain ⟨rRead, hrRead, hScalar⟩ :=
    coefficientRgSampledCanonicalNormalization_continuous_fibres_of_chartBounds
      D w₀ (y₀ w₀) (fun w y => (hScale w y).trans (hScale w₀ (y₀ w₀)).symm)
      (fun w y => (hProfile w y).trans (hProfile w₀ (y₀ w₀)).symm)
      (fun w => (hOperators w).1) CR hCR hd hm hKinetic hDet hRef
  refine ⟨rRead, hrRead, ?_⟩
  intro w _ U ε δ r B hδ hδε hε hεRead hr hre hCoeff hNorm hTrim t ht hCtrl
  obtain ⟨hMass, hSlope, htCont⟩ := coefficientRgSampledInitialReadout_continuous_of_normBound
    (fun y => (D w y).shell.p) U C.κ_pos (zero_lt_one.trans_le C.rho_ge_one)
    S.s.property hNorm hCoeff
  refine ⟨hMass, hSlope, htCont, ?_⟩
  intro j restrict
  let : CompactSpace (Y w) :=
    isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  let : CompactSpace (CoefficientRgHistoryCoordinateBall r) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hRestrict : Continuous restrict := continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_snd))
  let Z := range restrict
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_range hRestrict)
  let y (p : Z) : Y w := p.val.1
  let H (p : Z) := sourceCriticalHistoryOfCoordinates (t (y p)) (hmsosSampledExtendReadoutHistory p.val.2)
  have hy : Continuous y := continuous_fst.comp continuous_subtype_val
  have hH (k : ℕ) := coefficientRgSampledPrefixHistory_continuous (j := j) t htCont k
  have hq (k : ℕ) : Continuous fun p : Z => (H p).q k := (hH k).1.comp continuous_subtype_val
  have hl (k : ℕ) : Continuous fun p : Z => (H p).lambda k := (hH k).2.comp continuous_subtype_val
  have hHistory (p : Z) : SourceCriticalHistorySmall (H p) ε r := by
    apply sourceCriticalHistorySmall_of_coordinates hr hre (ht (y p))
    apply extendReadoutHistory_norm_le p.val.2 hr
    obtain ⟨u, hu⟩ := p.property
    rw [← hu]
    exact fun i => coefficientRgHistoryCoordinateBall_entry_le u.2 i.val
  obtain ⟨hz, hZ⟩ := hScalar w y hy (fun p => (H p).lambda) hl
    (fun p k => ((hHistory p).1 k).trans hεRead)
  let lift : Z × (ℝ × ℝ) → Y w × (ℝ × ℝ) := fun p => (y p.1, p.2)
  have hLift : Continuous lift := (hy.comp continuous_fst).prodMk continuous_snd
  let R (p : Z) := criticalCausalNormalization (criticalCanonicalNormalizationJet (D w (y p)) (H p).lambda)
  have hDen (p : Z) (k : ℕ) (ν : Fin 2) (q : ℝ × ℝ)
      (hq : q ∈ adaptedInfraredMomentumAnnulus (D w (y p)) k) :
      (1 + ((R p).z k : ℂ) * (adaptedInfraredCutoff (D w (y p)) k q : ℂ)) *
        linearDispersion (D w (y p)).shell ν q +
        (localDispersion (D w (y p)).shell ν q - linearDispersion (D w (y p)).shell ν q) /
          ((R p).Z (k - 1) : ℂ) ≠ 0 := by
    have hε₁ : ε ≤ 1 / 4 := hε.trans (C.epsilon_le.trans ((min_le_left _ _).trans (by norm_num)))
    have hz' (l : ℕ) : |(R p).z l| ≤ 1 / 4 := by
      cases l with
      | zero => rw [(R p).z_zero, abs_zero]; norm_num
      | succ l =>
        have h := (hCtrl (y p) (H p) (hHistory p)).1 l
        change ‖1 + ((R p).z (l + 1) : ℂ) - 1‖ ≤ ε at h
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans hε₁
    exact hmsosI103SampledCausalDenominator_ne_of_quadraticBound (D w (y p)) (R p).z (R p).Z
      (R p).Z_zero (fun l => ((R p).step l).2) hG
      (by rw [hScale]; exact hCap) (hTaylor w (y p)) k (fun l _ => hz' l) ν q hq
  have hInv := (hOperators w).2
  obtain ⟨xI, _, hImax⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (Y w)).Nonempty from ⟨y₀ w, mem_univ _⟩)
    hInv.norm.continuousOn
  obtain ⟨hp, hA, hχ, hL, hDisp⟩ := hGeom w
  rw [continuousOn_iff_continuous_domRestrict]
  exact hmsosI103SampledCausalReadouts_continuous_of_chart (fun p => D w (y p)) (fun p => U (y p))
    H S.s C hC hδ hδε hε (norm_nonneg (jetAdaptedMomentumInverse (D w xI)))
    (fun p => hScale w (y p)) (hInv.comp hy) (fun p => hImax (mem_univ (y p)))
    (fun ν => (hp ν).comp hy) (hA.comp hLift) (hχ.comp hLift)
    (fun ν => (hL ν).comp hLift) (fun ν => (hDisp ν).comp hLift)
    (fun n l z => (hCoeff n l z).comp hy) (fun p => hNorm (y p)) (fun p => hTrim (y p)) hq hl hz hZ
    (fun p => (hCtrl _ _ (hHistory p)).1)
    (fun p k => outerHistory_magnitude_le_of_small (H p) _ hr (hδ.trans hδε) (hHistory p) k)
    (fun p => (hCtrl _ _ (hHistory p)).2) hDen j

end TiltedIsing.Impl.Transfer
