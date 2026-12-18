-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledChartContinuity
public import TiltedIsing.Impl.Transfer.HmsosSampledCausalReadouts
public import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import Mathlib.Tactic

/-! # Finite history prefixes on the selected fixed-zero chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Set
open scoped ENNReal

private theorem prefixCoordinates_norm_le {j : ℕ}
    (u : Fin (j + 1) → CoefficientRgHistoryEntry) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, ‖u i‖ ≤ r) : ‖coefficientRgExtendHistoryEntries u‖ ≤ r := by
  have h (k : ℕ) : ‖if hk : k < j + 1 then u ⟨k, hk⟩ else 0‖ ≤ r := by
    split
    · exact hu _
    · simpa only [norm_zero] using hr
  let x := coefficientRgExtendHistoryEntries u
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) ≤ r
  refine max_le (lp.norm_le_of_forall_le' r fun k => (norm_fst_le _).trans (h k))
    (max_le (lp.norm_le_of_forall_le' r fun k => ((norm_fst_le _).trans (norm_snd_le _)).trans (h k))
      (lp.norm_le_of_forall_le' r fun k => ((norm_snd_le _).trans (norm_snd_le _)).trans (h k)))

private theorem outerHistory_magnitude_le_of_small
    (H : SourceCriticalHistory) (ζ : ℕ → ℂ) {e r : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : SourceCriticalHistorySmall H e r) (k : ℕ) :
    ((criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)).localCoefficients k).magnitude ≤ e := by
  have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
    (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
  have hq : ‖H.q k‖ ≤ r := by
    have h' := (le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i * ‖H.q i‖)) k).trans h.2.1
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans ((ENNReal.ofReal_le_ofReal_iff hr).mp h')
  apply (jetFlowLocalDecode_magnitude_le_norm
    ((fun w => (H.q k).1 w / 2), (fun w i => (H.q k).2 (w, i)), (H.lambda k : ℂ))).trans
  change max ‖fun w => (H.q k).1 w / 2‖ (max ‖fun w i => (H.q k).2 (w, i)‖ ‖(H.lambda k : ℂ)‖) ≤ e
  refine max_le ((pi_norm_le_iff_of_nonneg he).mpr fun w => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg he).mpr fun w => (pi_norm_le_iff_of_nonneg he).mpr fun i => ?_) ?_)
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (hq.trans h.2.2.2)))
  · exact (norm_le_pi_norm _ (w, i)).trans ((norm_snd_le _).trans (hq.trans h.2.2.2))
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using h.1 k

/-- On the selected fixed-zero chart, the signed seed and the common
physical shell bounds give the finite-readout input of the Brouwer solver.
The scalar radius is chosen once before any history prefix, density or
parameter. Each tested force is evaluated with the same signed seed and
causal normalization (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.finiteReadout_continuous_of_signedSeed_and_shellBounds
    {Q : Set OpenDensitySimplex} (hQ : IsCompact Q) (q₀ : Q)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (hScaleπ : S.constants.scale < Real.pi)
    (C CR : JetFlowConstants)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hCR : @JetFlowCalculusBounds coefficientRgReferenceSampler CR)
    (hRef : ∀ v (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds (A.cutoff v) k CR.κ CR.c₁ CR.cΓ (criticalComplexShells (A.cutoff v) z true k))
    {G : ℝ} (hG : 0 ≤ G) (hCap : G * S.s.val ≤ 1 / 8)
    (hTaylor : ∀ v k w q, q ∈ adaptedInfraredMomentumAnnulus (A.cutoff v) k →
      ‖localDispersion (A.cutoff v).shell w q - linearDispersion (A.cutoff v).shell w q‖ ≤
        G * infraredScale (A.cutoff v).shell k ^ 2) :
    let Y := DressedSourceParameter S.s.val S.b.val
    let X := Q × Y
    ∃ a : ℝ, 0 < a ∧ ∀ (U : ∀ v : X, JetKernel (A.cutoff v).shell.p)
      {ε δ r B : ℝ}, 0 ≤ δ → δ ≤ ε → ε ≤ C.ε₀ → ε ≤ a → 0 ≤ r → r ≤ ε →
      (∀ n l z, Continuous fun v => (U v).value n l z) →
      (∀ v, (U v).normAt C.κ C.ρ S.s.val ≤ ENNReal.ofReal B) →
      (∀ v, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U v) (A.cutoff v).shell 0).normAt
        C.κ C.ρ (infraredScale (A.cutoff v).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
      let t v := ((U v).localReadout (S.s.val / 2)).quartic.re
      (∀ v, |t v| + criticalFlowHistoryDecayConstant * r ≤ ε) →
      (∀ v H, SourceCriticalHistorySmall H ε r →
        let D := A.cutoff v
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
        let g := criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
        (∀ k, ‖1 + (R.z (k + 1) : ℂ) - 1‖ ≤ ε) ∧
        (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (g k))) →
      ∀ (j : ℕ),
        let restrict : X × CoefficientRgHistoryCoordinateBall r →
            X × (Fin (j + 1) → CoefficientRgHistoryEntry) := fun p => (p.1, fun i => p.2.val i.val)
        ContinuousOn (fun p => sourceCriticalForcingCoordinate (jetFlowLocalEncode
          (sourceSampledCausalCriticalBeta (A.cutoff p.1) (U p.1)
            (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgExtendHistoryEntries p.2)) j)))
          (range restrict) := by
  intro Y X
  let : FirstCountableTopology OpenDensitySimplex := by unfold OpenDensitySimplex; infer_instance
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (matchedBulkFlow_chartBall_isCompact _)
  let : CompactSpace X := by dsimp [X]; infer_instance
  let : T2Space X := by dsimp [X]; unfold OpenDensitySimplex at *; infer_instance
  let : FirstCountableTopology X := by dsimp [X]; infer_instance
  have hzero : physicalChartParameterNorm 0 ≤ S.b.val * S.s.val := by
    simpa [physicalChartParameterNorm] using (mul_nonneg S.b.property.le S.s.property.le)
  let x₀ : X := (q₀, ⟨0, hzero⟩)
  obtain ⟨hp, hKinetic, hA, hχ, _⟩ := A.geometry_continuous_of_prescribedPlus
    (A.prescribedPlus_of_bareMargin hMargin hSmall)
  obtain ⟨hD, hL⟩ := A.dispersion_continuous_of_bareMargin hMargin hSmall hScaleπ
  obtain ⟨hAop, hInv⟩ := coefficientRgSampledChartOperators_continuous_of_joint A.cutoff hA
  obtain ⟨xI, _, hImax⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set X).Nonempty from ⟨x₀, mem_univ _⟩)
    hInv.norm.continuousOn
  let I := ‖jetAdaptedMomentumInverse (A.cutoff xI)‖
  have hScale (v : X) : (A.cutoff v).shell.dStar = S.s :=
    (A.physical_chart v).1.trans (S.s_eq (A.weight v))
  have hProfile (v : X) : (A.cutoff v).shell.chi = honeycombShellCutoff := by
    rw [funext (A.physical_chart v).2.2.2.2.2]
    change (S.exactZero (A.weight v)).source.chart.chi = _
    rw [S.chart_eq (A.weight v)]
    rfl
  obtain ⟨a, ha, hScalar⟩ := coefficientRgSampledCanonicalNormalization_continuous_families_of_compactChart
    A.cutoff x₀ (fun v => (hScale v).trans (hScale x₀).symm)
    (fun v => (hProfile v).trans (hProfile x₀).symm) hAop
    (hKinetic.comp (continuous_id.prodMk continuous_const)) CR hCR hRef
  refine ⟨a, ha, ?_⟩
  intro U ε δ r B hδ hδε hε hεa hr hre hCoeff hNorm hTrim t ht hCtrl j restrict
  let : CompactSpace (CoefficientRgHistoryCoordinateBall r) :=
    isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hRestrict : Continuous restrict := continuous_fst.prodMk (continuous_pi fun i =>
    (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_snd))
  let Z := range restrict
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_range hRestrict)
  let f (p : Z) : X := p.val.1
  let D (p : Z) := A.cutoff (f p)
  let V (p : Z) := U (f p)
  let H (p : Z) := sourceCriticalHistoryOfCoordinates (t (f p)) (coefficientRgExtendHistoryEntries p.val.2)
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have htCont : Continuous t := (coefficientRgSampledInitialReadout_continuous_of_normBound
    (fun v => (A.cutoff v).shell.p) U C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) S.s.property
    hNorm hCoeff).2.2
  have hH (k : ℕ) := coefficientRgSampledPrefixHistory_continuous (j := j) t htCont k
  have hq (k : ℕ) : Continuous fun p : Z => (H p).q k := (hH k).1.comp continuous_subtype_val
  have hl (k : ℕ) : Continuous fun p : Z => (H p).lambda k := (hH k).2.comp continuous_subtype_val
  have hHistory (p : Z) : SourceCriticalHistorySmall (H p) ε r := by
    apply sourceCriticalHistorySmall_of_coordinates hr hre (ht (f p))
    apply prefixCoordinates_norm_le p.val.2 hr
    obtain ⟨u, hu⟩ := p.property
    rw [← hu]
    exact fun i => coefficientRgHistoryCoordinateBall_entry_le u.2 i.val
  obtain ⟨hz, hZ⟩ := hScalar f hf (fun p => (H p).lambda) hl
    (fun p k => ((hHistory p).1 k).trans hεa)
  let lift : Z × (ℝ × ℝ) → X × (ℝ × ℝ) := fun p => (f p.1, p.2)
  have hLift : Continuous lift := (hf.comp continuous_fst).prodMk continuous_snd
  let R (p : Z) := criticalCausalNormalization (criticalCanonicalNormalizationJet (D p) (H p).lambda)
  have hDen (p : Z) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) (hq : q ∈ adaptedInfraredMomentumAnnulus (D p) k) :
      (1 + ((R p).z k : ℂ) * (adaptedInfraredCutoff (D p) k q : ℂ)) *
        linearDispersion (D p).shell w q +
        (localDispersion (D p).shell w q - linearDispersion (D p).shell w q) / ((R p).Z (k - 1) : ℂ) ≠ 0 := by
    have hζ := (hCtrl (f p) (H p) (hHistory p)).1
    have hε₁ : ε ≤ 1 / 4 := hε.trans ((@JetFlowCalculusBounds.radius_le lastMode_commonF54SamplingKernel C hC).trans (by norm_num))
    have hz' (l : ℕ) : |(R p).z l| ≤ 1 / 4 := by
      cases l with
      | zero => rw [(R p).z_zero, abs_zero]; norm_num
      | succ l =>
        have h := hζ l
        change ‖1 + ((R p).z (l + 1) : ℂ) - 1‖ ≤ ε at h
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h
        exact h.trans hε₁
    exact hmsosI103SampledCausalDenominator_ne_of_quadraticBound (D p) (R p).z (R p).Z
      (R p).Z_zero (fun l => ((R p).step l).2) hG
      (by change G * (A.cutoff (f p)).shell.dStar.val ≤ _; rw [hScale]; exact hCap)
      (hTaylor (f p)) k (fun l _ => hz' l) w q hq
  rw [continuousOn_iff_continuous_domRestrict]
  exact hmsosI103SampledCausalReadouts_continuous_of_chart D V H S.s C hC hδ hδε hε (norm_nonneg _)
    (fun p => hScale (f p)) (hInv.comp hf) (fun p => hImax (mem_univ (f p)))
    (fun w => (hp w).comp hf) (hA.comp hLift) (hχ.comp hLift)
    (fun w => (hL w).comp hLift) (fun w => (hD w).comp hLift)
    (fun n l z => (hCoeff n l z).comp hf) (fun p => hNorm (f p)) (fun p => hTrim (f p)) hq hl hz hZ
    (fun p => (hCtrl _ _ (hHistory p)).1)
    (fun p k => outerHistory_magnitude_le_of_small (H p) _ hr (hδ.trans hδε) (hHistory p) k)
    (fun p => (hCtrl _ _ (hHistory p)).2) hDen j

/-- Restrict the joint moving-weight readout to one prescribed density.
The map in the quadratic parameter still uses the physical weight and
cutoff of the original chart (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgSampledFiniteReadout_continuousOn_densitySlice
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X) {r : ℝ} (j : ℕ)
    (f : (X × Y) × (Fin (j + 1) → CoefficientRgHistoryEntry) → CoefficientRgHistoryEntry)
    (hf : ContinuousOn f (range (fun p : (X × Y) × CoefficientRgHistoryCoordinateBall r =>
      (p.1, fun i => p.2.val i.val)))) :
    ContinuousOn (fun p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry) => f ((q, p.1), p.2))
      (range (fun p : Y × CoefficientRgHistoryCoordinateBall r => (p.1, fun i => p.2.val i.val))) := by
  let lift (p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry)) := ((q, p.1), p.2)
  have hLift : Continuous lift := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  refine hf.comp hLift.continuousOn ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨((q, p.1), p.2), rfl⟩

end TiltedIsing.Impl.Transfer
