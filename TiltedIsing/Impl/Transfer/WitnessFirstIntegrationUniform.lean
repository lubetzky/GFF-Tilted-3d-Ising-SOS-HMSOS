-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationCanonical
public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoff
import TiltedIsing.Impl.Transfer.WitnessMarkedFatChartSelection
import TiltedIsing.Impl.Transfer.WitnessMarkedNumericalMargins
import TiltedIsing.Impl.Transfer.WitnessMarkedCombinedExponential
import TiltedIsing.Impl.Transfer.WitnessOrdinaryEnvelopeRate
import TiltedIsing.Impl.Transfer.WitnessInsertionSmallnessRates
import TiltedIsing.Impl.Transfer.WitnessFirstStepZeroSource
import TiltedIsing.Impl.RG.TorusFirstTreesSpatialSeriesBounds
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Transfer

open Filter Lozenge Dimers Grassmann RG
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The zero-source and marked chart estimates with common constants and
thresholds, at the same torus cutoff and Gram representation. -/
@[expose] def WitnessUniformTorusChartBudgets {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ)
    (c r L K₀ b₀ : ℝ) : Prop :=
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) →
      ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
      let v := w.toLiquidHoneycombWeights
      let cut := cutOf β ξ T v y
      let Pfree := freeDimerPressure v
      ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      ∃ Cg uGram W B, TorusFirstStepCorrectGramRepresentation cut.cutoff
        (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg uGram W B ∧
      ∃ ordChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
        (∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ r →
        (∀ P z, (TorusFirstTreesInputChart.ordinary P).activity cut y q
          (c * Real.exp q) z W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P)) ∧
        (∀ P : RGTorusPattern T,
          rgIsFatTorusPattern T P ⟨marked.epsilonMarked β, marked.epsilonMarked_pos β hβ⟩
            ⟨marked.markedRadius β, marked.markedRadius_pos β hβ⟩ →
          ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
          ∀ z : ℂ, ‖z‖ ≤ Real.exp ((Pfree / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
            ch.activity cut y q (c * Real.exp q) z W B ≤
              Real.exp (-(Pfree / 2) * (rgTorusPatternSize P : ℝ))) ∧
        ∃ δt δf : ℝ≥0∞, δt + δf ≤ ENNReal.ofReal
          (K₀ * Real.exp (-b₀ * Real.rpow β (2/5))) ∧
        ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then
            ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity cut y q
              (c * Real.exp q) (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P) W B) *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (Pfree / 16))
                (rgTorusPatternSupport P) else 0) ≤ δt ∧
          (∑' P, if root ∈ rgTorusPatternSupport P then
            ENNReal.ofReal ((ordChart P).activity cut y q
              (c * Real.exp q) (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P) W B) *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (Pfree / 16))
                (rgTorusPatternSupport P) else 0) ≤ δf

set_option backward.isDefEq.respectTransparency false in
/-- The canonical norm bound and the zero-source partition unit, on
the same admissible parameters and with the same size threshold. -/
@[expose] def WitnessFirstIntegrationCanonicalWithUnit {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily Ξ) (c : ℝ) : Prop :=
  ∃ a C c₁ : ℝ, 0 < a ∧ 0 < C ∧ 0 < c₁ ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
      ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let cut := cutOf β ξ T w.toLiquidHoneycombWeights y
        IsUnit (externalCovarianceFunctional (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) ∧
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (n : ℕ) (hn : 1 ≤ n),
          singleInsertionNorm out a c x
            (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x n hn cut y c out) ≤
            C * Real.exp (-c₁ * max (n : ℝ) (D.fatSize β))

/-- Forgetting the unit conjunct gives the original canonical bound. -/
theorem WitnessFirstIntegrationCanonicalWithUnit.canonical {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D} {K : Set NormalizedLiquidWeight}
    {cutOf : RgCutoffFamily Ξ} {c : ℝ} (hc : 0 < c)
    (h : WitnessFirstIntegrationCanonicalWithUnit D marked K cutOf c) :
    WitnessFirstIntegrationCanonicalStatement D marked K cutOf := by
  obtain ⟨a,C,c₁,ha,hC,hc₁,h⟩ := h
  refine ⟨a,c,ha.le,hc,C,c₁,hC,hc₁,?_⟩
  filter_upwards [h] with β hβ hmem
  obtain ⟨N,hN⟩ := hβ hmem
  exact ⟨N, fun ξ hξ T hT hscale w hw y hy d out => (hN ξ hξ T hT hscale w hw y hy d out).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the conditional compact-weight assembly of
`eq:witness-insertion-smallness` (the proof of Proposition 5.46 [`prop:witness-first-integration`]).
The weight set `K` is fixed before the norm and decay constants.
`hpressure` is a common positive lower bound on the free pressure.
`hrow` is the common torus fast row bound for a positive interval of exponents.
`hcharts` supplies the ordinary and all-fat chart bounds, determinant
nonvanishing, and the two zero-source rooted budgets in one Gram
representation, at a common large-temperature and large-volume threshold.
Both estimates use the same first-step cutoff. The partition-unit property
follows from their zero-source rooted series. The conclusion is the canonical statement with
one choice of spatial exponent and decay constants for all the weights. -/
theorem witnessFirstIntegrationCanonicalWithUnit_of_commonCutoffBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily Ξ) (c : ℝ) (hc : 0 < c)
    (p r G L K₀ b₀ : ℝ) (hp : 0 < p) (hr : 0 < r) (hG : 0 < G)
    (hL : 1 ≤ L) (hK₀ : 0 < K₀) (hb₀ : 0 < b₀)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) :
    (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
      w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)), (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
        (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y) x z) ≤
        ENNReal.ofReal G) →
    WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀ →
    WitnessFirstIntegrationCanonicalWithUnit D marked K cutOf c := by
  intro hrow hcharts
  unfold WitnessUniformTorusChartBudgets at hcharts
  obtain ⟨a, u, rate, ha, hu, hrate, haRadius, hreserve, hmargins⟩ :=
    witnessMarked_numericalMargins D marked p r hp hr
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
  have hthin := witnessMarked_thinMargin_eventually D L a u rate
  let A := (1 - Real.exp (-rate))⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrate)))
  refine ⟨a, 8 * A, rate, ha, by positivity, hrate, ?_⟩
  filter_upwards [hcharts, hmargins, hthin, hsmallOrd] with β hcharts hmargins hthin hsmallOrd
  intro hβ
  obtain ⟨Nc, hcT⟩ := hcharts hβ
  obtain ⟨heps, Ng, hg⟩ := hmargins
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
    heps.trans (div_le_div_of_nonneg_right hpw (by norm_num))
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

/-- Projection of the common chart and row result to the canonical norm. -/
theorem witnessFirstIntegrationCanonical_of_commonCutoffBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily Ξ) (c : ℝ) (hc : 0 < c)
    (p r G L K₀ b₀ : ℝ) (hp : 0 < p) (hr : 0 < r) (hG : 0 < G)
    (hL : 1 ≤ L) (hK₀ : 0 < K₀) (hb₀ : 0 < b₀)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) :
    (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
      w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)), (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
        (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y) x z) ≤
        ENNReal.ofReal G) →
    WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀ →
    WitnessFirstIntegrationCanonicalStatement D marked K cutOf := by
  intro hrow hcharts
  exact (witnessFirstIntegrationCanonicalWithUnit_of_commonCutoffBudgets D marked K cutOf c hc
    p r G L K₀ b₀ hp hr hG hL hK₀ hb₀ hpressure hrow hcharts).canonical hc

/-- Compact-weight assembly at the original selected cutoff. -/
theorem witnessFirstIntegrationCanonical_of_uniformTorusBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c : ℝ) (hc : 0 < c) (dcap : ℝ) (hdcap : 0 < dcap)
    (p r G L K₀ b₀ : ℝ) (hp : 0 < p) (hr : 0 < r) (hG : 0 < G)
    (hL : 1 ≤ L) (hK₀ : 0 < K₀) (hb₀ : 0 < b₀)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) :
    let cutOf := witnessFirstStepCutoffFamily (TemperatureIndexedFamily.constant D) hparity hexistence
      c hc.le dcap hdcap
    (∀ (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (w : NormalizedLiquidWeight),
      w ∈ K → ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ s : ℝ, 0 ≤ s → s ≤ r →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)), (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2*s)
        (torusFirstStepActualFastPhysicalValue (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y) x z) ≤
        ENNReal.ofReal G) →
    WitnessUniformTorusChartBudgets D marked K cutOf c r L K₀ b₀ →
    WitnessFirstIntegrationCanonicalStatement D marked K cutOf := by
  intro cutOf
  exact witnessFirstIntegrationCanonical_of_commonCutoffBudgets D marked K cutOf c hc
    p r G L K₀ b₀ hp hr hG hL hK₀ hb₀ hpressure

end TiltedIsing.Impl.Transfer
