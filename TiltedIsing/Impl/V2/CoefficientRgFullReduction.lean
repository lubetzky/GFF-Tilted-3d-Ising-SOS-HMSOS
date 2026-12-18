-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgFull
import TiltedIsing.Impl.V2.CoefficientRgCoreFromGMT17
import TiltedIsing.Impl.V2.DiagonalLocalLimitEnergy
import TiltedIsing.Impl.V2.LocalFieldRealization
import TiltedIsing.Impl.V2.LocalFieldTight
import TiltedIsing.Impl.RG.CoefficientRgSectorCofinal
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import TiltedIsing.Impl.RG.HeightCovarianceFinal
import TiltedIsing.Impl.Probability.SeparatedIncrementHmsosMoment
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgLocalConvergence
import all TiltedIsing.Impl.Transfer.HmsosCoefficientRgLocalConvergence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import TiltedIsing.Impl.Transfer.HmsosSchwartzCellCovariance
import Mathlib.Tactic

/-! # Reductions for Theorem 5.1 [`thm:coefficient-rg`]; Corollary 5.57 [`cor:height-covariance-limit`] -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate SchwartzMap Classical

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Height
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)
open TiltedIsing.Impl.Probability

/-- The stopped selection with the cold bound retained on its actual
parameter. The germ, absolute convergence and uniform response estimates
may come from different arguments at this same law (Theorem 5.1 [`thm:coefficient-rg`]). -/
def TracePackageV2_1 : Prop :=
  ∀ F : Family, Admissible F →
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ C s₀ B q M : ℝ,
      0 < C ∧ 0 < s₀ ∧ 0 < B ∧ 0 < q ∧ 0 < M ∧
      ∀ᶠ β : ℝ in atTop, ∃ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
        let D := F.D.slice β
        let hξ := coefficientRgSlopeMemSlice F.range hx β
        let z := coefficientRgMovingScale B q β
        ∃ (ν : StationaryErgodicLozengeLaw) (w : W.weights)
          (T : Packet8NativeTrajectoryAt hb hx w.val z),
          CoefficientRgPrescribedSectorLocalLimit D hb x y hξ ν ∧
          HmsosMixingLozengeLaw ν ∧
          (∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
          CanonicalLimitV2_1 D hb hξ w.val ν ∧
          (letI : LinearOrder FieldOccurrence :=
             inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
           T.IsMatched ∧ T.SourceShellSummabilityByEdgeSet ∧
           (∀ U : Finset FieldOccurrence, U.Nonempty → FirstTreePhysicalSupport U →
             let n := firstTreeSupportWindowSize T.sites U
             let v := firstTreeWindowLabels T.sites n U
             Summable (fun i => ‖(TiltedIsing.Impl.Grassmann.monomialBasis n).coord v
               (firstStepFamilyCanonicalSourceSeriesTerm T.split T.packetOne.packingSize
                 (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter
                 (fun _ => 1) 1 (firstTreeWindowSite T.sites n) i)‖)) ∧
           (∃ r : ℝ, 0 < r ∧ ∀ E, MovingFirstStepSourceDoubleSummable T.split
             (T.packetOne.K T.weight) T.packetOne.packingSize
             (T.packetOne.packing T.weight) T.sites T.parameter r E) ∧
           (∃ (a c K : P188.Pos) (r : NNReal), 0 < r ∧ P188.Corrected T a c K r) ∧
           ∃ (J : JetFlowConstants) (b m k p l : ℝ), 0 < l ∧ 0 < m ∧
             J.c₁ / J.cΓ * (m * coefficientRgMovingScale B q β) ≤ 1 / 4 ∧
             Packet8SelectedCausalFlowCaps T J b m k p l ∧ Packet8SelectedRunningDisc T J) ∧
          physicalChartParameterNorm T.parameter.val ≤ M * z ∧
          (∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0]
            T.sourceLimit (E := E)) ∧
          (∀ E : Finset CoefficientRgEdge, ∃ r : ℝ, 0 < r ∧
            ∀ u : CoefficientRgFiniteSource E, ‖u‖ < r →
              Summable (fun j => T.shellSource j u)) ∧
          (∃ R : CoefficientRgBulkSourceResponseData ν, R.C ≤ C ∧ s₀ ≤ R.s₀) ∧
          let μ := hmsosDiagonalHeightLaw ν
          let A := packet8HeightDispersionOfChart T.native
          ∃ d a L, CenteredHeightScalarSpectralDensity μ d a A ∧
            HmsosInverseTranspose A L ∧ CoefficientRgLogHeightVariance μ a A L ∧
            let σ := Real.sqrt (a / |LinearMap.det A.toLinearMap|)
            HasGFFScalingLimit μ σ L ∧ LocalGffLimit μ σ L

/-- The Fourier normalization on all integral-zero Schwartz tests
(Corollary 5.57 [`cor:height-covariance-limit`]). -/
def NormalizationPackageV2_1 : Prop :=
  ∀ (a : ℝ) (A L : Plane ≃ₗ[ℝ] Plane), 0 < a → HmsosInverseTranspose A L →
    FourierNormalizationV2_1 a A L

/-- The affine covariance transfer, including the integral appearing in
the surface pairing (Corollary 5.57 [`cor:height-covariance-limit`]). -/
def AffineCovariancePackageV2_1 : Prop :=
  ∀ (ν : StationaryErgodicLozengeLaw) (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane),
    HmsosDiagonalHeightSecondMoment ν → CellFieldV2_1 (hmsosDiagonalHeightLaw ν) a A →
    (∀ (k : ℕ+) (f : 𝓢(Plane, ℝ)), (∫ u, f u) = 0 → ∀ᵐ M ∂ν.measure,
      Integrable (fun t => quantitativeCoordinateChangeG ν M t *
        f (coordinateChangeEuclideanProductMeasurableEquiv.symm
          (coordinateChangeRescale (k : ℝ) t)))) ∧
    SchwartzCovarianceV2_1 ν.measure (affinePairingV2_1 ν) a A

/-- The affine local tightness transfer (Corollary 5.57 [`cor:height-covariance-limit`]). -/
def AffineTightnessPackageV2_1 : Prop :=
  ∀ ν : StationaryErgodicLozengeLaw,
    let P := (hmsosDiagonalHeightLaw ν : Measure Height)
    LocalTightnessV2_1 P (testPairing P) →
    LocalTightnessV2_1 ν.measure (affinePairingV2_1 ν)

/-- The marked tails on all admitted tori and the prescribed sectors
with common constants for each compact liquid set (Theorem 5.1 [`thm:coefficient-rg`]). -/
def WitnessPackageV2_1 : Prop :=
  ∀ F : Family, ∀ hF : Admissible F,
    CoefficientRgMarkedEnvelopeTailCompletionStatement F.D F.K hF.1 F.range

private theorem bulkSourceV2_1_of_germ {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)
    (ν : StationaryErgodicLozengeLaw)
    (heq : ∀ E, Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0]
      T.sourceLimit (E := E))
    (hs : ∀ E : Finset CoefficientRgEdge, ∃ r : ℝ, 0 < r ∧
      ∀ u : CoefficientRgFiniteSource E, ‖u‖ < r → Summable (fun j => T.shellSource j u)) :
    BulkSourceV2_1 T ν := by
  intro E g f
  let := ν.probability
  have hz : hmsosPlaneSourceMgf ν.measure E 0 = 1 := by
    have h := hmsosPlaneSourceMgf_iteratedFDeriv ν.measure E
      (m := 0) Fin.elim0 (fun i => Fin.elim0 i)
    simpa [iteratedFDeriv_zero_apply, hmsosEdgeBlockEvent] using h
  have hl : AnalyticAt ℂ Complex.log (hmsosPlaneSourceMgf ν.measure E 0) := by
    rw [hz]
    exact analyticAt_clog Complex.one_mem_slitPlane
  have hg : AnalyticAt ℂ g 0 := hl.comp (hmsosPlaneSourceMgf_analyticAt _ _ _)
  refine ⟨hg, hg.congr (heq E), ?_, ?_⟩
  · obtain ⟨r, hr, hs'⟩ := hs E
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) hr, heq E]
      with u hu he
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact ⟨(hs' u hu).norm, he⟩
  · intro m hm e he v
    have hd := hmsosCanonicalCumulant_eq_derivative_log_mgf ν E hm e he
    exact ⟨hd, hd.trans (congrArg (fun D => D v) ((heq E).iteratedFDeriv ℂ m).eq_of_nhds)⟩

private theorem edgeDecayV2_1_of_response {ν : StationaryErgodicLozengeLaw} {C s : ℝ}
    (hs : 0 < s) (R : CoefficientRgBulkSourceResponseData ν)
    (hC : R.C ≤ C) (hs' : s ≤ R.s₀) : EdgeDecayV2_1 ν C s := by
  have shift {m : ℕ} (e : Fin m → CoefficientRgEdge) (p : ℝ) (hp : p ≤ 0) :
      (1 + R.s₀ * coefficientRgEdgeTupleDiameter e) ^ p ≤
        (1 + s * coefficientRgEdgeTupleDiameter e) ^ p := by
    have hD := coefficientRgEdgeTupleDiameter_nonneg e
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hs' hD) _) hp
  have hscale := R.s₀_pos
  have hc := R.C_pos
  have hc' := hc.trans_le hC
  constructor
  · intro m hm e
    rw [← Real.norm_eq_abs, ← Complex.norm_real, R.cumulant_eq m (by omega) e]
    apply (R.response_decay m hm e).trans
    have hD := coefficientRgEdgeTupleDiameter_nonneg e
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hC m) (by positivity))
      (shift e _ (by norm_num)) (by positivity) (by positivity)
  · intro e
    rw [← Real.norm_eq_abs, ← Complex.norm_real, R.cumulant_eq 2 (by decide) e]
    have hD := coefficientRgEdgeTupleDiameter_nonneg e
    exact (R.pair_response_decay e).trans
      (mul_le_mul hC (shift e _ (by norm_num)) (by positivity) hc'.le)

private theorem cellFieldV2_1_of_spectrum (ν : StationaryErgodicLozengeLaw)
    {a : ℝ} {A L : Plane ≃ₗ[ℝ] Plane} {d : Plane → ℝ}
    (hd : Measurable d)
    (hs : CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a A)
    (hv : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) a A L) :
    CellFieldV2_1 (hmsosDiagonalHeightLaw ν) a A := by
  let μ := hmsosDiagonalHeightLaw ν
  refine ⟨fun k f hf =>
    (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hd k f hf).2.2.2, ?_, ?_⟩
  · intro f g hf hg
    refine ⟨fun k => ?_, schwartzCellTestCovariance_tendsto_fourier_of_scalarSpectralDensity
      hs f g hf hg⟩
    have h := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hd k f hf).1
    have h' := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hd k g hg).1
    exact ⟨h, h.integrable_mul h'⟩
  · intro ψ hψ hc h1 _ χ hχ s hpos
    obtain ⟨X, hX, hm⟩ := exists_localFieldRealization μ hpos hψ hc hχ
    have he := diagonalLocalLimitEnergy_of_realization μ _ L
      (hmsosDiagonalHeightLaw_centered_root ν)
      (hmsosDiagonalHeightLaw_stationaryBoundedGradient ν).stationary
      (tied_of_card μ a A L hs.amplitude_pos hv) hψ hc h1 hχ hpos X hX hm
    have ht := isTightMeasureSet_localField (half_pos hpos) _ he
    refine ⟨X, fun k => (hm k).aemeasurable, fun k j i =>
      Eventually.of_forall (fun z => hX k z j i), ht.subset ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, rfl⟩

private theorem sectorUniqueV2_1_of_admissible (F : Family) (hF : Admissible F) :
    ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K, ∀ ν ν' : StationaryErgodicLozengeLaw,
        CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
          (coefficientRgSlopeMemSlice F.range hx β) ν →
        CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
          (coefficientRgSlopeMemSlice F.range hx β) ν' → ν = ν' := by
  filter_upwards [coefficientRgEventuallyDiagonal_of_containsDiagonalTori hF.2.2.2] with β he
  intro hb x y hx ν ν' hu hv
  obtain ⟨hx₁, hx₂⟩ := hF.1.2 _ hx
  obtain ⟨n, a, b, hn, ha, hba⟩ := hmsosWindingsConverge_exists x y hx₁ hx₂
  let v := fun k : ℕ+ => (k : ℕ)
  have hvv : Tendsto v atTop atTop := tendsto_PNat_val_atTop_atTop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (he hx (n ∘ v) (a ∘ v) (b ∘ v) (hn.comp hvv) ⟨ha.comp hvv, hba.comp hvv⟩)
  let u := fun k : ℕ+ => max k k₀
  have huu : Tendsto u atTop atTop := tendsto_atTop_mono (fun k => le_max_left k k₀) tendsto_id
  let j := v ∘ u
  have hj := hvv.comp huu
  have hd : ∀ k, (n (j k), a (j k), b (j k)) ∈ (F.D.slice β).diagonalTori :=
    fun k => hk₀ (u k) (le_max_right _ _)
  obtain ⟨_, h⟩ := hu (n ∘ j) (a ∘ j) (b ∘ j) hd (hn.comp hj) ⟨ha.comp hj, hba.comp hj⟩
  obtain ⟨_, h'⟩ := hv (n ∘ j) (a ∘ j) (b ∘ j) hd (hn.comp hj) ⟨ha.comp hj, hba.comp hj⟩
  have hh : (hmsosDiagonalHeightLaw ν : Measure Height) =
      (hmsosDiagonalHeightLaw ν' : Measure Height) :=
    heightMeasure_ext _ _ fun S η => tendsto_nhds_unique (h S η) (h' S η)
  rw [hmsosDiagonalHeightLaw_toMeasure, hmsosDiagonalHeightLaw_toMeasure] at hh
  have hr := hmsosRawMatchingObservation_isClosedEmbedding
  let : CompactSpace PlaneHoneycombMatching := ⟨hr.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hr.isClosed_range.isCompact)⟩
  have hc : Continuous (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    continuous_pi fun z => hmsosMatchingHeight_continuous z
  have hm := (hc.isClosedEmbedding matchingHeight_injective).measurableEmbedding.map_injective hh
  cases ν
  cases ν'
  cases hm
  rfl

/-- Combine the packages on the same native selection, without making any
of them hypotheses of the source statement. -/
theorem coefficientRgTheoremV2_1_of_packages :
    TracePackageV2_1 → NormalizationPackageV2_1 → AffineCovariancePackageV2_1 →
    AffineTightnessPackageV2_1 → WitnessPackageV2_1 → CoefficientRgTheoremV2_1 := by
  intro trace norm aff tight tails F hF
  obtain ⟨W, C, s, B, q, M, hC, hs, hB, hq, hM, ht⟩ := trace F hF
  refine ⟨⟨W, C, s, B, q, M, hC, hs, hB, hq, hM, ?_⟩, tails F hF⟩
  filter_upwards [ht, sectorUniqueV2_1_of_admissible F hF] with β hβ hu
  obtain ⟨hb, h⟩ := hβ
  refine ⟨hb, ?_⟩
  intro x y hx
  obtain ⟨ν, w, T, hlim, hmix, hρ, hcan, hmatch, hsize, hgerm, hsum, ⟨R, hRC, hRs⟩,
    d, a, L, hd, hL, hv, hg, hl⟩ := h x y hx
  let A := packet8HeightDispersionOfChart T.native
  obtain ⟨d', hm, _, hd'⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hd
  have ha := hd.amplitude_pos
  have hσ : 0 < Real.sqrt (a / |LinearMap.det A.toLinearMap|) :=
    Real.sqrt_pos.mpr (div_pos ha (abs_pos.mpr (LinearEquiv.isUnit_det' A).ne_zero))
  have h2 := hmsosDiagonalHeightSecondMoment_of_logHeightVariance ν ha hv
  have hcell := cellFieldV2_1_of_spectrum ν hm hd' hv
  obtain ⟨hi, hac⟩ := aff ν a A h2 hcell
  exact ⟨ν, hlim, fun ν' h' => hu hb x y hx ν' ν h' hlim, hmix, hρ, w, T,
    hcan, hmatch, hsize, bulkSourceV2_1_of_germ T ν hgerm hsum,
    edgeDecayV2_1_of_response hs R hRC hRs, h2, d', a, L, hm, hd', hL, hv,
    hσ, hg, hl, norm a A L ha hL, hcell, hi, hac, tight ν hcell.2.2⟩


end TiltedIsing.V2

end
