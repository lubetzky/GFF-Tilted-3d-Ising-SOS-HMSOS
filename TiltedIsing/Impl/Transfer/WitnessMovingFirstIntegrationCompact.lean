-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingCompactCharts
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCovariance
import TiltedIsing.Impl.Transfer.WitnessMovingRates
import TiltedIsing.Impl.Transfer.WitnessMovingQuotient
import TiltedIsing.Impl.Transfer.WitnessMarkedNumericalMargins
import TiltedIsing.Impl.Transfer.WitnessMarkedFatThresholds
import TiltedIsing.Impl.Transfer.WitnessMarkedFatExponential
import TiltedIsing.Impl.Transfer.WitnessMarkedTreeFinite
import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly
import Mathlib.Tactic

/-! # The compact-weight estimate at the matched first integration -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology RG Dimers Lozenge Grassmann
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach InnerProductSpace

private theorem movingFastSymbol_norm_le_of_planar (F : DressedDispersionSourceFastFamily)
    (a M : ℝ) (ha : 0 < a) (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖dressedSourceFastSpatialMatrixElement F z x‖))
    (hm : firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement F z) ≤ M)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M := by
  let f := dressedSourceFastSpatialMatrixElement F z
  let g (x : HexCoord) := f x * Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))
  have hn (x : HexCoord) : ‖g x‖ = ‖f x‖ := by
    simp [g, Complex.norm_exp, Complex.mul_re]
  have hle (x : HexCoord) : ‖g x‖ ≤ firstIntegrationSpatialWeight a x * ‖f x‖ := by
    rw [hn]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hg : Summable (fun x => ‖g x‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [← witnessMovingFastSymbol_latticeFourier F z k hk]
  exact ((norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum hle hs)).trans hm

set_option backward.isDefEq.respectTransparency false in
/-- Compact-weight form of the matched witness bound, using the prescribed radius, the bare
Kasteleyn symbol and the uniform weighted exterior and fast estimates.

Statement (Proposition 5.46 [`prop:witness-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]).
* D and marked are the fixed admissible and merged witness inputs.
* The exterior cutoff uses the prescribed radius and the original operator.
* All quantitative first-step inputs are explicit in the helper.
* The conclusion chooses the interaction norm and decay constants before
  the weight, size, source parameter, twist, root and witness threshold.
* The spatial norm includes the scalar coordinate and the full torus envelope. -/
theorem witnessMovingFirstIntegrationCompact_of_uniformKernels
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (d c : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = d)
    (hbare : ∀ w z, (sourceFastSetup (family w) z).mu =
      kasteleynSymbol w.val.toLiquidHoneycombWeights)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hbExt : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
        M * d ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32)
    (hfast : ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (w : K)
      (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar),
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
        firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M) :
    WitnessMovingFirstIntegrationCompactBound D marked K family cutOf c := by
  obtain ⟨rowRadius, Mfast, hrowRadius, hMfast, hfast'⟩ := hfast
  let G := 24 * Real.exp (rowRadius * Real.sqrt 2) * Mfast
  have hG : 0 < G := by dsimp [G]; positivity
  let uGram := Real.sqrt (p/16)
  have huGram : 0 < uGram := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨radius, L, hradius, _, hL, hthinEnv, hcharts⟩ :=
    witnessMovingCompactCharts_of_externalInputs K hexistence hparity p M b d c
      (3*Mfast) hp hM hbExt hd hc.le (by positivity) hmargin hpress hexterior cutOf hcut
  obtain ⟨ef, Rf, hcharts⟩ := hcharts D.shapeConstant D.shapeConstant_pos
  obtain ⟨a, u, rate, ha, hu, hrate, haRadius, hreserve, hmargins⟩ :=
    witnessMarked_numericalMargins D marked p (min (radius / 2) rowRadius) hp
      (lt_min (by positivity) hrowRadius)
  let ε := radius / 2
  let q := 2*a + ε
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqmax : q ≤ radius := by
    have h := haRadius.trans (min_le_left _ _)
    dsimp [q, ε]
    linarith
  have haRow : 2*a ≤ rowRadius := haRadius.trans (min_le_right _ _)
  let b := u / (16 * G)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hsmall : 16 * G * b ≤ u := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 16 * G ≠ 0 by positivity)]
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
  have hsmallOrd := (tendsto_order.mp hdecay).2 b hb0
  have hthin := witnessMarked_thinMargin_eventually D L a u rate
  have hmarkedFat := witnessMarkedFatness_eventually D marked ef.1 Rf.1 ef.2
  have hordFatSmall := (tendsto_order.mp D.epsilon_tendsto_zero).2 (min ef.1 (p / 32))
    (lt_min ef.2 (by positivity))
  have hordFatRadius := D.fatRadius_tendsto_top.eventually_ge_atTop (2 * Rf.1)
  let tail := (1 - Real.exp (-rate))⁻¹
  have htail : 0 < tail := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrate)))
  refine ⟨a, 8*tail, rate, ha, by positivity, hrate, ?_⟩
  filter_upwards [hthinRate, hfatRate, hmargins, hthin, hsmallOrd, hmarkedFat, hordFatSmall,
    hordFatRadius, eventually_ge_atTop (1 : ℝ)] with β hthinRate hfatRate hmargins hthin
      hsmallOrd hmarkedFat hordFatSmall hordFatRadius hβone
  intro hβ
  let eOrd : {r : ℝ // 0 < r} := ⟨D.epsilon β, D.epsilon_pos β hβ⟩
  let rOrd : {r : ℝ // 0 < r} := ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
  let eMark : {r : ℝ // 0 < r} := ⟨marked.epsilonMarked β, marked.epsilonMarked_pos β hβ⟩
  let rMark : {r : ℝ // 0 < r} := ⟨marked.markedRadius β, marked.markedRadius_pos β hβ⟩
  obtain ⟨Nm, hMark⟩ := hcharts eMark rMark hmarkedFat.1 hmarkedFat.2
  obtain ⟨No, hOrd⟩ := hcharts eOrd rOrd (hordFatSmall.le.trans (min_le_left _ _))
    (by dsimp [rOrd]; linarith)
  obtain ⟨Ng, hGap⟩ := hmargins.2
  obtain ⟨Nf, hfatRate⟩ := hfatRate hβ
  refine ⟨max (max Nm No) (max Ng Nf), ?_⟩
  intro ξ hξ T hT hN w z y hy d out
  let F := family w
  let cut := cutOf w
  have hw := (hcut w).1
  let v := w.val.toLiquidHoneycombWeights
  have hgram := witnessMovingTorus_correctGram_of_symbol F Mfast hMfast
    (fun z k hk => movingFastSymbol_norm_le_of_planar F rowRadius Mfast hrowRadius z (hfast' w z).1
      (hfast' w z).2 k hk)
  have hrow := witnessMovingStencilRow_le_of_weightedNorm F rowRadius Mfast hrowRadius hMfast
    (fun z T y => witnessMovingFastQuotient_weightedNorm_le_of_planar F rowRadius Mfast hrowRadius z
      (hfast' w z).1 (hfast' w z).2 T y)
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hyall : ∀ i, ‖y i‖ = 1 := by
    intro i
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hNm := (le_max_left Nm No).trans ((le_max_left (max Nm No) _).trans hN)
  have hNo := (le_max_right Nm No).trans ((le_max_left (max Nm No) _).trans hN)
  have hNg := (le_max_left Ng Nf).trans ((le_max_right (max Nm No) _).trans hN)
  have hNf := (le_max_right Ng Nf).trans ((le_max_right (max Nm No) _).trans hN)
  obtain ⟨W, B, hinner, hWnorm, hBnorm⟩ := hgram z T y v uGram huGram
  let Wn := fun j => ‖W j‖
  let Bn := fun j => ‖B j‖
  have hwSym : (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights := by
    rw [hw]
    exact hbare w z
  have hinner' : ∀ f j, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup F z)
      f j = ⟪W j, B f⟫_ℂ := by
    rw [hw]
    exact hinner
  obtain ⟨C, hcoef⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  let thinChart := fun P : RGTorusPattern T => TorusFirstTreesInputChart.ordinary P
  let thinCoef := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y
  let fatCoef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y
  let activity (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (v : ℂ) :=
    witnessMovingChartActivity cut y q (c * Real.exp q) ch v Wn Bn
  have hOrdThin (P : RGTorusPattern T) (v : ℂ) :
      activity P (thinChart P) v ≤ ‖v‖ * L ^ (2 * rgTorusPatternSize P) := by
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    have he : ((thinChart P).patchMatrix cut.cutoff.weights y).det = 1 := by
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile cut.cutoff.d.1 q (c * Real.exp q)
      (thinChart P).selected v ((thinChart P).patchMatrix cut.cutoff.weights y).det Wn Bn ≤ _
    rw [he]
    have h := hthinEnv w q hq hqmax Γ τ hτ Wn Bn hWnorm hBnorm (thinChart P).selected (fun _ => rfl) v
    simpa only [(thinChart P).size_eq, rgTorusPatternSize] using h
  have hfatChoose (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        activity P ch (fatCoef P) ≤ Real.exp (-(p/2) * rgTorusPatternSize P) := by
    obtain ⟨ch, hh⟩ := hOrd w T (D.bounded_shape T hT) hNo P (C.torus_fat_shape T hT P hP)
    obtain ⟨hdet, hact⟩ := hh y hy0 hy1 hy2
    refine ⟨ch, hdet, hact Wn Bn hWnorm hBnorm q hq hqmax _ ?_⟩
    have hf := (hcoef T hT cut.cutoff.weights y hyall P).2
    rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at hf
    apply hf.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (hordFatSmall.le.trans (min_le_right _ _)) (by positivity)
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
  have hbound (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s) :
      IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y)
        (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) ∧
      (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y))
          (witnessSpatialInteraction D β ξ hT cut y c out)) j)‖)) ∧
      WitnessMovingOrdinaryTupleSummable D β ξ hT F z cut y c out ∧
      singleInsertionNorm out a c x
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) ≤
        (8*tail) * Real.exp (-rate * max (s : ℝ) (D.fatSize β)) := by
    obtain ⟨mkChart, hmk⟩ := witnessMarkedFatCharts_of_shape D marked β hβ ξ hξ T hT x s hs
      (fun P ch => (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        ∀ v : ℂ, ‖v‖ ≤ Real.exp ((p/32) * (2 * (rgTorusPatternSize P : ℝ))) →
          activity P ch v ≤ Real.exp (-(p/2) * rgTorusPatternSize P)) (by
      intro P hP
      obtain ⟨ch, hd⟩ := hMark w T (D.bounded_shape T hT) hNm P hP
      exact ⟨ch, (hd y hy0 hy1 hy2).1, (hd y hy0 hy1 hy2).2 Wn Bn hWnorm hBnorm q hq hqmax⟩)
    let hmkDet := fun P hP => (hmk P hP).1
    let sp := witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s hs cut y C
      ordChart mkChart hordDet hmkDet
    let f := tail * Real.exp (-rate * max (s : ℝ) (D.fatSize β))
    have hf : 0 < f := by dsimp [f]; positivity
    have hordinary (root) :
        (∑' P, if root ∈ rgTorusPatternSupport P then
          sp.movingOrdPlace a ε c Wn Bn P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
            (rgTorusPatternSupport P) else 0) ≤ ENNReal.ofReal (ordinaryMass β) := by
      have hr := witnessMovingOrdinaryRate_le_of_budgets cut y a ε c u (p/16) ha.le hu.le hreserve Wn Bn
        thinChart ordChart thinCoef fatCoef root δt δf (hthinOrd root) (hfatOrd root)
      refine hr.trans ?_
      dsimp only [δt, δf]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [ordinaryMass]
      rw [add_mul]
      have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hβone (by norm_num)
      have hB := (mul_le_mul_of_nonneg_left hpow D.c₀_pos.le).trans (D.fatSize_lower β hβ)
      have hpow0 := Real.rpow_nonneg (show 0 ≤ β by linarith) (2/5)
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hpow0
      · apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_mul]
        apply neg_le_neg
        calc
          _ ≤ ((3*p/32) * D.c₀) * Real.rpow β (2/5) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpow0
          _ = (3*p/32) * (D.c₀ * Real.rpow β (2/5)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    have hmarked : (∑' P, sp.movingMarkPlace a ε c Wn Bn P * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ ENNReal.ofReal (f + f) := by
      rw [ENNReal.ofReal_add hf.le hf.le]
      exact witnessMovingMarkedRate_exp_le_of_margins D marked β hβ ξ hξ T hT x s hs cut y hyall C
        ordChart mkChart hordDet hmkDet a ε c L u p (p/2) rate hu.le hrate hmargins.1 Wn Bn
        (zero_le_one.trans hL) hOrdThin (mul_nonneg D.C₀_pos.le (by positivity)) hthin
        (fun P hP => (hmk P hP).2) (hGap T hNg)
    let m := f + f
    have hm : 0 < m := add_pos hf hf
    have ho0 : 0 ≤ ordinaryMass β := by dsimp [ordinaryMass]; positivity
    have hl0 : ENNReal.ofReal (b / m) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hb0 hm)).ne'
    obtain ⟨hunit, hlog, htuple, hnorm⟩ := witnessMovingUnitSpatialKernel_norm_le_of_rates
      D marked β hβ ξ hξ T hT x s hs
      cut y hy0 hy1 hy2 F z hwSym sp a ε c ha.le hε hc out W B hinner' u hu
      (ENNReal.ofReal G) (ENNReal.ofReal (ordinaryMass β)) (ENNReal.ofReal m) (ENNReal.ofReal (b / m))
      hl0 ENNReal.ofReal_ne_top (hrow a ha.le haRow z T y) hordinary hmarked
      (witnessMarkedTreeDenominator_ne_top_of_rates b m (ordinaryMass β) G u hb0 hm ho0
        hsmallOrd.le hG.le hu hsmall)
    refine ⟨hunit, hlog, htuple, ?_⟩
    have hn := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * m)).mp
      (hnorm.trans (witnessMarkedTreeENNRealBound_of_rates b m (ordinaryMass β) G u hb0 hm ho0
        hsmallOrd.le hG.le hu hsmall))
    convert hn using 1
    dsimp [m, f]
    ring
  obtain ⟨hunit, hlog, htuple, _⟩ := hbound (0, false) 1 le_rfl
  exact ⟨hunit, hlog, htuple, fun x s hs => (hbound x s hs).2.2.2⟩

/-- The compact bound when the cutoff and bare symbol come from a full moving class. -/
theorem witnessMovingFirstIntegrationCompact_of_uniformInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (A s₀ bStar c : ℝ) (hc : 0 < c)
    (hclass : WitnessMovingCompactClassInputs K family cutOf A s₀ bStar (2 * Real.exp 1 * c))
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hbExt : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
        M * d ^ (j : ℕ))
    (hmargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt (A * s₀) ≤ p / 32)
    (hfast : ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (w : K)
      (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar),
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
        firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M) :
    WitnessMovingFirstIntegrationCompactBound D marked K family cutOf c := by
  obtain ⟨hA, hs₀, _, hclass⟩ := hclass
  exact witnessMovingFirstIntegrationCompact_of_uniformKernels D marked hexistence hparity
    K family cutOf (A * s₀) c (mul_pos hA hs₀) hc
    (fun w => ⟨(hclass w).2.2.1, (hclass w).2.2.2.1, (hclass w).2.2.2.2.1⟩)
    (fun w => (hclass w).2.2.2.2.2.1)
    p M b hp hM hbExt hpress hexterior hmargin hfast

end TiltedIsing.Impl.Transfer
end
