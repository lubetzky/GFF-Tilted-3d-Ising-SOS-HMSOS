-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalExceptionalChart
import all TiltedIsing.Impl.Transfer.WitnessMovingCompactCharts
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusRegularError
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalExceptionalChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusWeightedCompact
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformExterior
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCovariance
import TiltedIsing.Impl.RG.TorusFirstTreesFatChartSelection
import Mathlib.Tactic

/-! # The spatial reserve of the exceptional ultraviolet estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology InnerProductSpace FirstSourceGaussianBanach

/-- Every fat pattern admits a chart with the same strictly negative rate.
The Gram constants, chart exponent and thin envelope are common over all
recorded exterior radii in the fixed positive interval.
The pressure in the exponent may be replaced by any common positive lower bound
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingCompactCharts_with_spatialReserve
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weight : ι → K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p M b lo hi c Cg : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hlo : 0 < lo) (hc : 0 ≤ c) (hCg : 0 < Cg)
    (hsmall : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (cut : ι → TorusFirstStepCutoff)
    (hcut : ∀ w, (cut w).cutoff.weights = (weight w).val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧
      lo ≤ (cut w).cutoff.d.val ∧ (cut w).cutoff.d.val ≤ hi) :
    let u := Real.sqrt (p/16)
    ∃ a L : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ L ∧ a = min 1 (b * Real.sqrt lo / 2) ∧
      (∀ w : ι, ∀ q : ℝ, 0 ≤ q → q ≤ a →
        ∀ (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
          (τ : AddChar HexCoord ℂ), (∀ x, ‖τ x‖ = 1) →
        ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
          (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
          (∀ f, B f ≤ correctGramBlackBound Cg u f) →
        ∀ {n t : ℕ} (S : SelectedPatchSupport n t), (∀ j, S.patch j = none) →
        ∀ v : ℂ, witnessMovingChartEnvelope (cut w).cutoff Γ τ (cut w).profile
          (cut w).cutoff.d.1 q (c * Real.exp q) S v 1 W B ≤ ‖v‖ * L^(2*n)) ∧
      ∀ H > 0, ∃ ε₀ R₀ : {r : ℝ // 0 < r},
        ∀ ε R : {r : ℝ // 0 < r}, ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N : ℕ, ∀ w : ι, ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → N ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
          ∃ ch : TorusFirstTreesInputChart P,
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            (ch.patchMatrix (cut w).cutoff.weights y).det ≠ 0 ∧
            ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
              (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
              (∀ f, B f ≤ correctGramBlackBound Cg u f) →
              ∀ q : ℝ, 0 ≤ q → q ≤ a →
              ∀ v : ℂ, ‖v‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                witnessMovingChartActivity (cut w) y q (c * Real.exp q) ch v W B ≤
                  Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ)) := by
  intro u
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  let c' := c * Real.exp 1
  let Ce := 3 * Real.exp 1 * M
  have hc' : 0 ≤ c' := by dsimp [c']; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  let a := min 1 (b * Real.sqrt lo / 2)
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha₁ : a ≤ 1 := min_le_left _ _
  let L := max (c'*Ce + max 1 (Real.sqrt (1+u^2))) (c'*Ce/Real.sqrt lo + max 1 (Cg/u))
  have hL : 1 ≤ L := by
    dsimp [L]
    exact (le_max_left (1:ℝ) _).trans ((le_add_of_nonneg_left (mul_nonneg hc' hCe)).trans
      (le_max_left _ _))
  let A := 1 + Cg/u + c'*Ce/Real.sqrt lo
  let η := p / (16 * (1 + |Real.log A|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hloss : η * (1/2 + Real.log A) ≤ p/16 := by
    calc
      _ ≤ η * (1 + |Real.log A|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log A)]) hη.le
      _ = _ := by dsimp [η]; field_simp
  have exterior (w : ι) (q : ℝ) (hq : 0 ≤ q) (hqa : q ≤ a)
      (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
      (τ : AddChar HexCoord ℂ) (hτ : ∀ x, ‖τ x‖ = 1) :=
    witnessFirstStep_torusExterior_of_uniformPlanar firstParametersProfile M b hM hb
      (weight w).val.toLiquidHoneycombWeights (hplanar (weight w).val (weight w).property) (cut w).cutoff.d.val q
        (cut w).cutoff.d.property (cut w).radius_le_half hq (hqa.trans ha₁)
        ((hqa.trans (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hcut w).2.2.1) hb.le) (by norm_num))) Γ
        (τ.compAddMonoidHom Γ.subtype) (fun γ => hτ γ.val)
  refine ⟨a, L, ha, ha₁, hL, rfl, ?_, ?_⟩
  · intro w q hq hqa Γ inst τ hτ W B hW hB n t S hS v
    obtain ⟨hw, hprof, hrad, _⟩ := hcut w
    rw [hprof]
    have hdeg : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    apply (witnessMovingChartEnvelope_mono (cut w).cutoff firstParametersProfile Γ τ
      S v 1 (cut w).cutoff.d.val W B q q _ c' le_rfl (by positivity) hdeg).trans
    obtain ⟨hwhite, hblack⟩ := exterior w q hq hqa Γ τ hτ
    rw [← hw] at hwhite hblack
    have hd₁ : (cut w).cutoff.d.val ≤ 1 := (cut w).radius_le_half.trans (by norm_num)
    exact (witnessMovingOrdinaryEnvelope_le_of_exterior (cut w).cutoff firstParametersProfile
      lo (cut w).cutoff.d.val q c' Ce Cg u hlo hrad hd₁ hc' hCe Γ τ W B hW hB n t S hS v hwhite
      (fun i => (hblack n t S i).1)).2
  · intro H hH
    obtain ⟨ε₀, R₀, hnode⟩ :=
      torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
    refine ⟨ε₀, R₀, ?_⟩
    intro ε R hε hR
    obtain ⟨N, hN⟩ := hnode ε R hε hR
    refine ⟨N, ?_⟩
    intro w T hTH hNT P hP
    obtain ⟨hw, hprof, hrad, hcap⟩ := hcut w
    obtain ⟨x, z, n, t, S, ST, hn, hB, hW, rfl, hcharts, _, hdual, htransform⟩ :=
      hN (weight w).val.toLiquidHoneycombWeights T hTH hNT P hP
    let ch : TorusFirstTreesInputChart P := ⟨x, z, n, t, S, hn, hB, hW, hcharts⟩
    refine ⟨ch, ?_⟩
    intro y hy0 hy1 hy2
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let det := (ch.patchMatrix (cut w).cutoff.weights y).det
    have hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
      rw [← hn] at hdual
      nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
    have hdet : Real.exp ((p - η) * n) ≤ ‖det‖ := by
      have h := (htransform y hy0 hy1 hy2).1
      rw [← hn] at h
      apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (hpress (weight w).val (weight w).property) η) (Nat.cast_nonneg _)))
      simpa only [det, TorusFirstTreesInputChart.patchMatrix, ch, hw] using h
    refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet), ?_⟩
    intro W B hWnorm hBnorm q hq hqa coef hcoef
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    have hdeg : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    have hcoef' : ‖coef‖ ≤ Real.exp (p / 32 * (2 * n)) := by
      simpa only [hn, rgTorusPatternSize] using hcoef
    obtain ⟨hwhite, hblack⟩ := exterior w q hq hqa Γ τ hτ
    rw [← hw] at hwhite hblack
    change witnessMovingChartEnvelope (cut w).cutoff Γ τ (cut w).profile
      (cut w).cutoff.d.1 q (c * Real.exp q) S coef det W B ≤ _
    rw [hprof]
    apply (witnessMovingChartEnvelope_mono (cut w).cutoff firstParametersProfile Γ τ
      S coef det (cut w).cutoff.d.val W B q q _ c' le_rfl (by positivity) hdeg).trans
    apply (witnessMovingFatEnvelope_le_of_exterior (cut w).cutoff firstParametersProfile
      c' Ce Cg u (cut w).cutoff.d.val q hc' hCe hCg hu (cut w).cutoff.d.property
      Γ τ W B hWnorm hBnorm n t S p η (p/32) coef det hwhite (hblack n t S) hcount hcoef' hdet).trans
    apply Real.exp_le_exp.mpr
    rw [← show n = rgTorusPatternSize P from hn, show -(p / 2) * (n : ℝ) = (-p / 4) * (2 * n) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcost : c' * Ce * Real.sqrt (cut w).cutoff.d.val ≤ p / 32 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcap) (mul_nonneg hc' hCe)).trans hsmall
    have hlog : Real.log (1 + Cg/u + c' * Ce / Real.sqrt (cut w).cutoff.d.val) ≤ Real.log A := by
      apply Real.log_le_log (by positivity)
      dsimp only [A]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg hc' hCe)
        (Real.sqrt_pos.mpr hlo) (Real.sqrt_le_sqrt hrad))
    have hbudget : η / 2 + η * Real.log (1 + Cg/u + c' * Ce / Real.sqrt (cut w).cutoff.d.val) ≤
        p / 16 := by
      calc
        _ ≤ η / 2 + η * Real.log A := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hη.le)
        _ = η * (1 / 2 + Real.log A) := by ring
        _ ≤ _ := hloss
    linarith only [hp, hu₂, hcost, hbudget]

/-- The discarded torus tuples obey the size and output-diameter bounds at
every physical cutoff in a common interval and one representative radius. The mass, two rates, and diameter
reserve are fixed before the weight, torus, and twist
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingTorusExceptionalWeightedMass_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi c : ℝ) (hlo : 0 < lo) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B rate η s : ℝ), 0 < B ∧ 0 < rate ∧ 0 < η ∧ 0 < s ∧
      s = min (min 1 (b * Real.sqrt lo / 2) / 2) (min (rowRadius / 2) (p / 192)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (a : ℝ) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let X (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT (weightOf w).val.toLiquidHoneycombWeights y p *
          torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeffMass (i : I) := ∑ U : Finset (Fin (2 * d)), if U.Nonempty then
      ENNReal.ofReal (‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun j => X (i.2 j)))‖ * Real.exp ((s / 2) *
          Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
            (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))) else 0
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑' i : I, if torusFirstStepImageTorusLarge T a i then
        coeffMass i / ((i.1 + 1).factorial : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  let uGram := Real.sqrt (p / 16)
  have huGram : 0 < uGram := Real.sqrt_pos.mpr (by positivity)
  have hCg : 0 < 3 * Cfast := by positivity
  obtain ⟨chartRadius, L, hchartRadius, _, hL, hRadius, hthinEnv, hcharts⟩ :=
    witnessMovingCompactCharts_with_spatialReserve K weightOf hexistence hparity p M b lo hi c
      (3 * Cfast) hp hM hb hlo hc hCg hmargin hpress hexterior cutOf hcut
  obtain ⟨ef, Rf, hcharts⟩ := hcharts D.shapeConstant D.shapeConstant_pos
  let G := 24 * Real.exp (rowRadius * Real.sqrt 2) * rowMass
  have hG : 0 < G := by dsimp only [G]; positivity
  let η := p / 64
  let s := min (chartRadius / 2) (min (rowRadius / 2) (p / 192))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hs : 0 < s := lt_min (half_pos hchartRadius) (lt_min (half_pos hrowRadius) (by positivity))
  have hsChart : 2 * s ≤ chartRadius := by
    have h : s ≤ chartRadius / 2 := min_le_left _ _
    linarith
  have hsRow : 2 * s ≤ rowRadius := by
    have h : s ≤ rowRadius / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hvη : η + η + 6 * s ≤ p / 16 := by
    have h : s ≤ p / 192 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [η]
    linarith
  let indexed := TemperatureIndexedFamily.constant D
  obtain ⟨Kt, hKt, hthinRate⟩ := torusFirstTrees_thinRootedSum_expBound_indexed indexed L (p/16)
    hL (by positivity)
  obtain ⟨Kf, hKf, hfatRate⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope indexed
    (p/2) (p/16) (by positivity) (by positivity) (by linarith)
  let decayRate := min D.c₀ ((3 * p / 32) * D.c₀)
  have hdecayRate : 0 < decayRate := lt_min D.c₀_pos (mul_pos (by positivity) D.c₀_pos)
  let ordinaryMass (β : ℝ) := (Kt + Kf) * Real.exp (-decayRate * Real.rpow β (2 / 5))
  have hdecay : Tendsto ordinaryMass atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hdecayRate)).const_mul (Kt + Kf)
    simpa [ordinaryMass, Function.comp_def, neg_mul] using h
  have hsmall := (tendsto_order.mp hdecay).2 (η / (8 * (G + 1))) (by positivity)
  have hordFatSmall := (tendsto_order.mp D.epsilon_tendsto_zero).2 (min ef.1 (p / 32))
    (lt_min ef.2 (by positivity))
  have hordFatRadius := D.fatRadius_tendsto_top.eventually_ge_atTop (2 * Rf.1)
  refine ⟨4 * (Kt + Kf), decayRate, η, s, by positivity, hdecayRate, hη, hs, ?_, ?_⟩
  · dsimp only [s]
    rw [hRadius]
  filter_upwards [hthinRate, hfatRate, hsmall, hordFatSmall, hordFatRadius,
    eventually_ge_atTop (1 : ℝ)] with β hthinRate hfatRate hsmall hordFatSmall hordFatRadius hβone
  intro hβ
  let eOrd : {r : ℝ // 0 < r} := ⟨D.epsilon β, D.epsilon_pos β hβ⟩
  let rOrd : {r : ℝ // 0 < r} := ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
  obtain ⟨No, hOrd⟩ := hcharts eOrd rOrd (hordFatSmall.le.trans (min_le_left _ _))
    (by dsimp only [rOrd]; linarith)
  obtain ⟨Nf, hfatRate⟩ := hfatRate hβ
  refine ⟨max No Nf, ?_⟩
  intro ξ hξ T hT hN w y hy0 hy1 hy2 cut S hF hbare a degree out I X coeffMass
  have hw : cut.cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights := (hcut w).1
  let v := (weightOf w).val.toLiquidHoneycombWeights
  have hgram := witnessMovingTorus_correctGram_of_symbol (family w) Cfast hCfast (hfast w)
  have hrowBound := witnessMovingStencilRow_le_of_weightedNorm (family w) rowRadius rowMass
    hrowRadius hrowMass (fun z T y => witnessMovingFastQuotient_weightedNorm_le_of_planar
      (family w) rowRadius rowMass hrowRadius z (hrow w z).1 (hrow w z).2 T y)
  have htransport (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (h : F = family w) :
      ∃ z' : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar,
        sourceFastSetup F z = sourceFastSetup (family w) z' ∧
        witnessMovingFastQuotient (T := T) F z y =
          witnessMovingFastQuotient (T := T) (family w) z' y := by
    subst F
    exact ⟨z, rfl, rfl⟩
  obtain ⟨z, hzSetup, hzCov⟩ := htransport S.family S.member hF
  have hNo := (le_max_left No Nf).trans hN
  have hNf := (le_max_right No Nf).trans hN
  have hyall : ∀ i, ‖y i‖ = 1 := by
    intro i
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  obtain ⟨W, B, hinner, hWnorm, hBnorm⟩ := hgram z T y v uGram huGram
  let Wn := fun j => ‖W j‖
  let Bn := fun j => ‖B j‖
  have hinner' : ∀ f j, witnessMovingCorrectedCovariance T y cut.cutoff.weights
      (sourceFastSetup S.family S.member) f j = ⟪W j, B f⟫_ℂ := by simpa only [hw, hzSetup] using hinner
  obtain ⟨C, hcoef⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  let thinChart := fun P : RGTorusPattern T => TorusFirstTreesInputChart.ordinary P
  let thinCoef := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y
  let fatCoef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y
  let activity (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (v : ℂ) :=
    witnessMovingChartActivity cut y (2 * s) (c * Real.exp (2 * s)) ch v Wn Bn
  have hOrdThin (P : RGTorusPattern T) (v : ℂ) :
      activity P (thinChart P) v ≤ ‖v‖ * L ^ (2 * rgTorusPatternSize P) := by
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    have he : ((thinChart P).patchMatrix cut.cutoff.weights y).det = 1 := by
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile cut.cutoff.d.1 (2 * s) (c * Real.exp (2 * s))
      (thinChart P).selected v ((thinChart P).patchMatrix cut.cutoff.weights y).det Wn Bn ≤ _
    rw [he]
    have h := hthinEnv w (2 * s) (by positivity) hsChart Γ τ hτ Wn Bn hWnorm hBnorm
      (thinChart P).selected (fun _ => rfl) v
    simpa only [cut, (thinChart P).size_eq, rgTorusPatternSize] using h
  have hfatChoose (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        activity P ch (fatCoef P) ≤ Real.exp (-(p/2) * rgTorusPatternSize P) := by
    obtain ⟨ch, hh⟩ := hOrd w T (D.bounded_shape T hT) hNo P (C.torus_fat_shape T hT P hP)
    obtain ⟨hdet, hact⟩ := hh y hy0 hy1 hy2
    have hcoefFat : ‖fatCoef P‖ ≤ Real.exp (p / 32 * (2 * (rgTorusPatternSize P : ℝ))) := by
      have hf := (hcoef T hT cut.cutoff.weights y hyall P).2
      rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at hf
      apply hf.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (hordFatSmall.le.trans (min_le_right _ _)) (by positivity)
    refine ⟨ch, hdet, ?_⟩
    exact hact Wn Bn hWnorm hBnorm (2 * s) (by positivity) hsChart (fatCoef P) hcoefFat
  let ordChart (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hfatChoose P hP) else thinChart P
  have hordDet (P : RGTorusPattern T) : ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0 := by
    by_cases hP : C.torusFatPart T hT P = 0
    · rw [show ordChart P = thinChart P from dite_eq_right (not_not.mpr hP)]
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
    · rw [show ordChart P = Classical.choose (hfatChoose P hP) from dite_eq_left hP]
      exact (Classical.choose_spec (hfatChoose P hP)).1
  let δt := ENNReal.ofReal (Kt * Real.exp (-D.c₀ * Real.rpow β (2/5)))
  let δf := ENNReal.ofReal (Kf * Real.exp (-(3*p/32) * D.fatSize β))
  let thinAct P := ENNReal.ofReal (activity P (thinChart P) (thinCoef P))
  let fatAct P := ENNReal.ofReal (activity P (ordChart P) (fatCoef P))
  have hthinOrd := hthinRate hβ ξ hξ C T hT thinAct (by
    intro P
    apply ENNReal.ofReal_le_ofReal
    apply (hOrdThin P _).trans
    have h := (hcoef T hT cut.cutoff.weights y hyall P).1
    rw [rgTorusPatternSupport_card] at h
    rw [mul_pow, mul_comm (L ^ (2 * rgTorusPatternSize P))]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hL) _))
  have hfatZero (P) (hP : C.torusFatPart T hT P = 0) : fatAct P = 0 := by
    simp [fatAct, activity, fatCoef, rgTorusLabelledFatCoefficient, hP,
      witnessMovingChartActivity, witnessMovingChartEnvelope]
  have hfatPoint (P) : fatAct P ≤ ENNReal.ofReal (Real.exp (-(p/2)*rgTorusPatternSize P)) := by
    by_cases hP : C.torusFatPart T hT P = 0
    · rw [hfatZero P hP]
      exact bot_le
    · apply ENNReal.ofReal_le_ofReal
      simpa only [fatAct, ordChart, dite_eq_left hP] using (Classical.choose_spec (hfatChoose P hP)).2
  have hfatOrd (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if root ∈ rgTorusPatternSupport P then fatAct P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16)) (rgTorusPatternSupport P)
        else 0) ≤ δf := by
    have h := hfatRate ξ hξ C T hT hNf fatAct hfatZero hfatPoint root
    rwa [show -(p/2 - 2*(p/16)) / 4 = -(3*p/32) by ring] at h
  let δ := ENNReal.ofReal (ordinaryMass β)
  have hroot (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if root ∈ rgTorusPatternSupport P then
        (thinAct P + fatAct P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (η + η + 6 * s))
          (rgTorusPatternSupport P) else 0) ≤ δ := by
    refine (ENNReal.tsum_le_tsum (g := fun P => if root ∈ rgTorusPatternSupport P then
      (thinAct P + fatAct P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16))
        (rgTorusPatternSupport P) else 0) ?_).trans ?_
    · intro P
      by_cases hP : root ∈ rgTorusPatternSupport P
      · simp only [ite_eq_left hP]
        apply mul_le_mul_of_nonneg_left _ bot_le
        unfold TiltedIsing.Impl.rootedTreeExpWeight
        apply EReal.exp_monotone
        exact_mod_cast mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hvη)
          (by positivity : 0 ≤ ((rgTorusPatternSupport P).card : ℝ≥0∞))
      · simp only [ite_eq_right hP, le_refl]
    calc
      _ = (∑' P, if root ∈ rgTorusPatternSupport P then thinAct P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16)) (rgTorusPatternSupport P) else 0) +
          (∑' P, if root ∈ rgTorusPatternSupport P then fatAct P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16)) (rgTorusPatternSupport P) else 0) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun P => ?_
        split_ifs <;> simp only [add_mul, add_zero]
      _ ≤ δt + δf := add_le_add (hthinOrd root) (hfatOrd root)
      _ ≤ δ := by
        dsimp only [δt, δf, δ]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [ordinaryMass]
        rw [add_mul]
        have hpow : Real.rpow β (2 / 5) ≤ Real.sqrt β := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hβone (by norm_num)
        have hfatSize := (mul_le_mul_of_nonneg_left hpow D.c₀_pos.le).trans (D.fatSize_lower β hβ)
        have hpow₀ := Real.rpow_nonneg (zero_le_one.trans hβone) (2 / 5)
        apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
        · exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hpow₀)
        · apply Real.exp_le_exp.mpr
          rw [neg_mul, neg_mul]
          exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_right _ _) hpow₀).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfatSize (by positivity)))
  have hreal : 4 * (G * ordinaryMass β / η) ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 8 * (G + 1) by positivity)).mp hsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hη).mpr
    have hm : 0 ≤ ordinaryMass β := by dsimp only [ordinaryMass]; positivity
    linarith only [h, hm]
  have hratio : 4 * (ENNReal.ofReal G * δ / ENNReal.ofReal η) ≤ 2⁻¹ := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hη,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    norm_num at h ⊢
    exact h
  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by norm_num
  have hlt : 4 * (ENNReal.ofReal G * δ / ENNReal.ofReal η) < 1 :=
    hratio.trans_lt (by norm_num)
  have hrow' := hrowBound s hs.le hsRow z T y
  simp only [← hzCov] at hrow'
  apply lastMode_movingTorusExceptionalMass_normalized_le_of_cellBounds T a
  intro x
  have h := lastMode_movingTorusExceptionalWeightedMass_le_of_chartRates D β hβ ξ hξ hT C cut y hy0 hy1 hy2
    S hbare ordChart hordDet a c η η s hs.le hc hη.le hη (ENNReal.ofReal G) δ ENNReal.ofReal_ne_top hlt out
    hrow' W B hinner' hroot x
  refine le_trans ?_ (h.trans ?_)
  · apply ENNReal.tsum_le_tsum
    intro i
    split_ifs with hi
    · apply ENNReal.div_le_div_right
      apply Finset.sum_le_sum
      intro U _
      split_ifs with hU
      · simp only [X, ← hw]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        obtain ⟨ht, hd⟩ := lastMode_outputDiameter_le_physicalTreeLength T out U
        have hsq := Real.sqrt_le_sqrt hd
        rw [show 4 * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
          (U.image out) ^ 2 =
            (2 * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst (U.image out)) ^ 2
          by ring, Real.sqrt_sq (by positivity)] at hsq
        nlinarith [mul_le_mul_of_nonneg_left hsq hs.le]
      · exact bot_le
    · exact bot_le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (ENNReal.div_le_div_left (tsub_le_tsub_left hratio 1) _) bot_le) bot_le).trans_eq ?_
  rw [hhalf, div_eq_mul_inv, inv_inv]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  have hδ₀ : 0 ≤ ordinaryMass β := by dsimp only [ordinaryMass]; positivity
  rw [← ENNReal.ofReal_mul hδ₀, ← ENNReal.ofReal_mul (mul_nonneg hδ₀ (by norm_num)),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  unfold ordinaryMass
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional ultraviolet log error has one temperature
threshold and torus-size cutoff over all indexed physical cutoff witnesses. -/
theorem lastMode_movingTorusRegularError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi c : ℝ) (hlo : 0 < lo) (hc : 0 ≤ c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B rate η s : ℝ), 0 < B ∧ 0 < rate ∧ 0 < η ∧ 0 < s ∧
      s = min (min 1 (b * Real.sqrt lo / 2) / 2) (min (rowRadius / 2) (p / 192)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut c out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let weight (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y c out →
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (weight U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  obtain ⟨B, rate, η, s, hB, hrate, hη, hs, hReserve, hbound⟩ :=
    lastMode_movingTorusExceptionalWeightedMass_with_spatialReserve D hexistence hparity
      K weightOf family cutOf lo hi c hlo hc hcut p M b hp hM hb hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  refine ⟨B, rate, η, s, hB, hrate, hη, hs, hReserve, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN w y hy₀ hy₁ hy₂ cut S hSF hbare d' out a log G X regular weight hlog htuple
  have hmass := hbound ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hSF hbare a out
  rw [← (hcut w).1] at hmass
  exact lastMode_movingTorusRegularError_of_exceptionalMass hT S cut c out B rate η s hmass hlog htuple

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional physical chart error has one temperature
threshold and torus-size cutoff over all indexed physical cutoff witnesses. -/
theorem lastMode_movingUltraviolet_physicalExceptionalChartError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi r : ℝ) (hlo : 0 < lo) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B rate η s : ℝ), 0 < B ∧ 0 < rate ∧ 0 < η ∧ 0 < s ∧
      s = min (min 1 (b * Real.sqrt lo / 2) / 2) (min (rowRadius / 2) (p / 192)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y r out →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let b₀ j := (out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if b₀ j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows b₀ x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-rate * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  obtain ⟨B, rate, η, s, hB, hrate, hη, hs, hReserve, hbound⟩ :=
    lastMode_movingTorusRegularError_with_spatialReserve D hexistence hparity
      K weightOf family cutOf lo hi r hlo hr.le hcut p M b hp hM hb hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  refine ⟨B, rate, η, s, hB, hrate, hη, hs, hReserve, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN w y hy₀ hy₁ hy₂ cut S hSF hbare d' out a log G X regular hlog htuple
    τ hτ κ ρ scale hρ hscale hradius hweight Λ b₀ x v nsite fourier rB rW weight rows actual
  have hmass := hbound ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hSF hbare out hlog htuple
  exact lastMode_movingUltraviolet_physicalExceptionalChartError_of_weightedLog hT S cut r out B rate η s hr
    hmass hlog τ hτ κ ρ scale hρ hscale hradius hweight

end TiltedIsing.Impl.Transfer
