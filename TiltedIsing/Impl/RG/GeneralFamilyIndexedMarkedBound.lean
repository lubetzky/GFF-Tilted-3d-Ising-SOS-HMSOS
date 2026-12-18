-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMarkedCharts
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.Analysis.Normed.Ring.Lemmas
import TiltedIsing.Impl.Transfer.WitnessMarkedFatChartSelection
import TiltedIsing.Impl.Transfer.WitnessMarkedCombinedExponential
import TiltedIsing.Impl.Transfer.WitnessOrdinaryEnvelopeRate
import TiltedIsing.Impl.Transfer.WitnessInsertionSmallnessRates
import TiltedIsing.Impl.Transfer.WitnessFirstStepZeroSource
import Mathlib.Tactic

/-! # The supplied witness estimate on the indexed quantitative cutoff -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers Grassmann Transfer
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

local instance indexedWitnessJointTopologicalRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

/-- The canonical norm bound and the zero-source partition unit, on
the same admissible parameters and with the same size threshold. -/
@[expose] def IndexedWitnessFirstIntegrationWithUnit
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (m : CoefficientRgMarkedEnvelopeFamily F) (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∃ a C c₁ : ℝ, 0 < a ∧ 0 < C ∧ 0 < c₁ ∧
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    let marked := m.slice β
    ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
      ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let cut := cutOf β ξ T w.toLiquidHoneycombWeights y
        IsUnit (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) ∧
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (n : ℕ) (hn : 1 ≤ n),
          singleInsertionNorm out a c x
            (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x n hn cut y c out) ≤
            C * Real.exp (-c₁ * max (n : ℝ) (D.fatSize β))

/-- The ordinary and marked chart budgets give the zero-source partition
unit and the canonical marked norm on the same actual slice. -/
theorem indexedWitnessFirstIntegrationWithUnit_of_chartBudgets
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) (hc : 0 < c)
    (p r G L K₀ b₀ : ℝ) (hp : 0 < p) (hr : 0 < r) (hG : 0 < G)
    (hL : 1 ≤ L) (hK₀ : 0 < K₀) (hb₀ : 0 < b₀)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) :
    (∀ (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
      w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)), (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
        (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y) x z) ≤
        ENNReal.ofReal G) →
    GeneralFamilyIndexedMarkedChartBudgets F.D m K cutOf c r L K₀ b₀ →
    IndexedWitnessFirstIntegrationWithUnit F.D m K cutOf c := by
  intro hrow hcharts
  unfold GeneralFamilyIndexedMarkedChartBudgets at hcharts
  obtain ⟨a, u, rate, ha, hu, hrate, haRadius, hreserve, hmargins⟩ :=
    generalFamilyIndexedMarkedMargins F m p r L hp hr p 0 hp
  have haRow : a ≤ r := by linarith
  obtain ⟨H, hH, hprofile⟩ := torusFirstTrees_pinProfile_uniform_row (2*a) (by positivity)
  let b := u / (16 * G)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsmall : 16 * G * b ≤ u := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 16 * G ≠ 0 by positivity)]
  let o (β : ℝ) := K₀ * Real.exp (-b₀ * Real.rpow β (2/5))
  have hdecay : Tendsto o atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hb₀)).const_mul K₀
    simpa [o, Function.comp_def, neg_mul] using h
  have hsmallOrd := (tendsto_order.mp hdecay).2 b hb
  let A := (1 - Real.exp (-rate))⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrate)))
  refine ⟨a, 8 * A, rate, ha, by positivity, hrate, ?_⟩
  filter_upwards [hcharts, hmargins, hsmallOrd] with β hcharts hmargins hsmallOrd
  intro D marked hβ
  obtain ⟨Nc, hcT⟩ := hcharts hβ
  obtain ⟨heps, _, hthin, Ng, hg⟩ := hmargins hβ
  refine ⟨max Nc Ng, ?_⟩
  intro ξ hξ T hT hN w hw y hy d out
  have hNc : Nc ≤ T.scale := (le_max_left _ _).trans hN
  have hNg : Ng ≤ T.scale := (le_max_right _ _).trans hN
  let cut := cutOf β ξ T w.toLiquidHoneycombWeights y
  let pw := freeDimerPressure w.toLiquidHoneycombWeights
  have hpw : p ≤ pw := hpressure w hw
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hyall : ∀ i, ‖y i‖ = 1 := by
    intro i
    fin_cases i
    · change ‖y 0‖ = 1
      rw [hy0, norm_one]
    · exact hy1
    · exact hy2
  obtain ⟨C, Cg, uGram, W, B, hgram, ordChart, hort, hbudgets⟩ :=
    hcT ξ hξ T hT hNc w hw y ⟨hy0, hy1, hy2⟩
  obtain ⟨ho, hfat, δt, δf, hδ, hrates⟩ := hbudgets (2*a) (by positivity) haRadius
  have hunit : IsUnit (externalCovarianceFunctional
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
    let δ := ENNReal.ofReal (o β)
    let den := 1 - 4 * (ENNReal.ofReal G * δ / ENNReal.ofReal u)
    have hsmallReal : 4 * (G * o β / u) ≤ 1/2 := by
      have h := (le_div_iff₀ (show 0 < 16 * G by positivity)).mp hsmallOrd.le
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hu).mpr
      nlinarith
    have hden : ENNReal.ofReal (1/2) ≤ den := by
      have heq : ENNReal.ofReal (4 * (G * o β / u)) =
          4 * (ENNReal.ofReal G * δ / ENNReal.ofReal u) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ENNReal.ofReal_div_of_pos hu, ENNReal.ofReal_mul hG.le, ENNReal.ofReal_ofNat]
      dsimp only [den]
      rw [← heq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hdenPos : den ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hden)
    have hfinite : δ / den ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hdenPos
    have hrootProfile (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
        (∑' z : QuotientHexVertex (rgPeriodLattice T.basis), ENNReal.ofReal
          (Real.exp (-(2*a) * torusFirstTreesQuotientEdgeCost
            (rgPeriodLattice T.basis) z.1 x.1))) ≤ H := by
      simpa only [torusFirstTrees_quotientEdgeCost_comm _ _ x.1] using hprofile T x
    have hseries := torusFirstTrees_chartSeries_le_of_rootedRates
      (F := (∅ : Finset (RGTorusEdgeOrbit T))) D β hβ ξ hξ hT C cut ordChart y hy0 hy1 hy2
      0 0 (2*a) c 0 L u le_rfl le_rfl (by positivity) hc.le le_rfl zero_le_one hL hu out
      Cg uGram (ENNReal.ofReal G) δ H hH
      (by simpa only [mul_zero] using hrow β ξ T w hw y ⟨hy0, hy1, hy2⟩ 0 le_rfl hr.le)
      hrootProfile
      (by simpa only [zero_mul, ENNReal.ofReal_zero, mul_zero, zero_add, add_zero] using hfinite)
      hort W B hgram (by simpa only [mul_zero, zero_add] using ho)
    have hbounds := hseries (by
      intro root
      obtain ⟨ht, hf⟩ := hrates root
      have hmul (P : RGTorusPattern T) :
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P) ≤
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pw/16))
              (rgTorusPatternSupport P) := by
        have hpw' : 0 ≤ pw/16 := by linarith
        rw [firstTreeExpWeight_ofReal _ hu.le, firstTreeExpWeight_ofReal _ hpw']
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
      simp only [mul_zero, zero_add, add_zero, Complex.ofReal_zero, witnessSourceMultiplier_zero, mul_one]
      refine le_trans ?_ ((add_le_add ht hf).trans hδ)
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro P
      split_ifs
      · rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hmul P) bot_le)
          (mul_le_mul_of_nonneg_left (hmul P) bot_le)
      · simp)
    have hmarked (root : QuotientHexVertex (rgPeriodLattice T.basis)) :=
      (hbounds.1 root).2
    have hconstant : torusFirstTreesActualConstantTaylorMass cut y c 0 out
        (torusFirstTreesInputBaseScalar (F := (∅ : Finset (RGTorusEdgeOrbit T)))
          D β ξ hT cut.cutoff.weights y) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ hbounds.2.1
      simp only [zero_mul, ENNReal.ofReal_zero, mul_zero, add_zero]
      exact ENNReal.div_ne_top (by dsimp [δ]; finiteness) hdenPos
    have habs := torusFirstTrees_actualTaylorMass_ne_top_of_rooted cut y c (0/2) 0 out
      (torusFirstTreesInputBaseScalar (F := (∅ : Finset (RGTorusEdgeOrbit T)))
        D β ξ hT cut.cutoff.weights y) (by norm_num) le_rfl hconstant
      (fun root => ne_top_of_le_ne_top (hmarked root)
        (torusFirstTrees_kernelTaylorMass_le_marked cut y c (0/2) 0 out _ root))
    have hlog := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c 0 le_rfl out
      (fun z => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern z) *
        torusFirstTreesInputBaseScalar (F := (∅ : Finset (RGTorusEdgeOrbit T)))
          D β ξ hT cut.cutoff.weights y z) (fun _ => 0) (by simp)
      (by simpa only [torusFirstTrees_patchInputSign_coordinate_norm] using habs)
    dsimp only at hlog
    unfold witnessSpatialInteraction
    rw [hlog.1]
    exact isUnit_normedSpaceExp_algebra _
  refine ⟨hunit, ?_⟩
  intro x n hn
  obtain ⟨mkChart, hmk⟩ :=
    witnessMarkedFatCharts_of_allFatBudget D marked β hβ ξ hξ T hT x n hn cut y c (2*a) pw W B hfat
  have hmkDet : ∀ P, marked.fatEnvelope β ξ T hT x n P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0 := fun P hP => (hmk P hP).1
  let sp := witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x n hn cut y C
    ordChart mkChart hort hmkDet
  have hepsw : marked.epsilonMarked β ≤ pw / 16 :=
    (heps.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right hpw (by norm_num))
  have hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
      Real.exp (-(pw / 2) + 12*a + 2*u) ≤ Real.exp (-2*rate) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _))
      (hg T hNg)
    linarith
  have hmark := witnessMarkedRate_exp_le_of_margins D marked β hβ ξ hξ T hT x n hn cut y hyall C
    ordChart mkChart hort hmkDet a 0 c L u pw (pw/2) rate hu.le hrate hepsw W B
    (zero_le_one.trans hL) (by simpa only [add_zero] using ho)
    (mul_nonneg D.C₀_pos.le (by positivity)) hthin
    (fun P hP => by simpa only [add_zero] using (hmk P hP).2) hgap
  let f := A * Real.exp (-rate * max (n : ℝ) (D.fatSize β))
  have hf : 0 < f := by dsimp [f]; positivity
  have hm : (∑' P, sp.markPlace a 0 c W B P * TiltedIsing.Impl.rootedTreeExpWeight
      (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ ENNReal.ofReal (f + f) := by
    rw [ENNReal.ofReal_add hf.le hf.le]
    exact hmark
  have hor (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if root ∈ rgTorusPatternSupport P then
        sp.ordPlace a 0 c W B P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P) else 0) ≤ ENNReal.ofReal (o β) := by
    obtain ⟨ht, hf⟩ := hrates root
    refine (witnessOrdinaryEnvelopeRate_le_of_budgets D marked β hβ ξ hξ T hT x n hn
      cut y C ordChart mkChart hort hmkDet a 0 c u (pw/16) ha.le hu.le
      (hreserve.trans (div_le_div_of_nonneg_right hpw (by norm_num))) W B root δt δf
      (by simpa only [add_zero] using ht) (by simpa only [add_zero] using hf)).trans hδ
  have hnorm := witnessUnitSpatialKernel_real_norm_le_of_rates D marked β hβ ξ hξ T hT x n hn
    cut y hy0 hy1 hy2 sp a 0 c ha.le le_rfl hc out Cg uGram W B hgram u b (f + f) (o β)
    G hu hb (add_pos hf hf) (by dsimp [o]; positivity) hsmallOrd.le hG.le hsmall
    (hrow β ξ T w hw y ⟨hy0, hy1, hy2⟩ a ha.le haRow) hor hm
    hunit
  convert hnorm using 1
  dsimp [f]
  ring

/-- The supplied marked family has its first-integration bound uniformly on
a compact set of liquid weights, at the explicit pressure-selected cutoff.
All radii and constants are fixed before the actual temperature slice. -/
theorem generalFamilyIndexedMarkedFirstIntegration_of_externalInputs
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    IndexedWitnessFirstIntegrationWithUnit F.D m K
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c := by
  let exterior := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  obtain ⟨hM, hb, hplanar⟩ := exterior.choose_spec.choose_spec
  let mass := exterior.choose
  let rate := exterior.choose_spec.choose
  let cut := witnessFirstStepPressureCutoff c dcap mass hc hdcap hM
  obtain ⟨p, hp, hpK⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨d₀, hd₀, hfloor, hmargin⟩ :=
    witnessFirstStepPressureCutoff_radiusBounds K hK c p dcap mass hc hp hdcap hM hpK
  have hspec (w : NormalizedLiquidWeight) :=
    witnessFirstStepPressureCutoff_spec c dcap mass hc hdcap hM w.toLiquidHoneycombWeights
  obtain ⟨r,G,L,K₀,b₀,hr,hG,hL,hK₀,hb₀,hrow,hcharts⟩ :=
    indexedMarkedChartBudgets_of_radiusBounds F.D m K hK hparity hexistence cut c p mass rate d₀
      hc hp hM hb hd₀ hfloor (fun w _ => (hspec w).1)
      (fun w _ => (hspec w).2.1) hmargin hpK (fun w _ => hplanar w.toLiquidHoneycombWeights)
  exact indexedWitnessFirstIntegrationWithUnit_of_chartBudgets F m K _ c hc
      p r G L K₀ b₀ hp hr hG hL hK₀ hb₀ hpK hrow hcharts

end TiltedIsing.Impl.RG.Weak51

