-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingAllFatCharts
public import TiltedIsing.Impl.Transfer.WitnessMovingExterior
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound
public import TiltedIsing.Impl.Transfer.WitnessMovingQuotient
import TiltedIsing.Impl.Transfer.WitnessMovingRates
import TiltedIsing.Impl.Transfer.WitnessMovingStencilRow
import TiltedIsing.Impl.Transfer.WitnessMarkedNumericalMargins
import TiltedIsing.Impl.Transfer.WitnessMarkedFatThresholds
import TiltedIsing.Impl.Transfer.WitnessMarkedFatExponential
import TiltedIsing.Impl.Transfer.WitnessMarkedTreeFinite
import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly
import Mathlib.Tactic

/-! # First integration of a localized witness at a fixed liquid weight -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology RG Dimers Lozenge Grassmann
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- The spatial bound and well-definedness of the exact normalized matched kernel.
The same estimate gives summable coordinates of the unmarked ultraviolet
logarithm. The constants and temperature threshold precede the moving family member, shape,
twist, root and insertion size (the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
def WitnessMovingFirstIntegrationBound {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (F : DressedDispersionSourceFastFamily) (cut : TorusFirstStepCutoff) (a c : ℝ) : Prop :=
  ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (y : Fin 3 → ℂ), IsUnitTwist y →
      ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) ∧
        (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
            (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z y))
            (witnessSpatialInteraction D β ξ hT cut y c out)) j)‖)) ∧
        WitnessMovingOrdinaryTupleSummable D β ξ hT F z cut y c out ∧
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          singleInsertionNorm out a c x
            (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs F z cut y c out) ≤
            C * Real.exp (-rate * max (s : ℝ) (D.fatSize β))

set_option backward.isDefEq.respectTransparency false in
/-- Fixed-weight eq. (5.61) [`eq:witness-insertion-smallness`], Proposition 5.46 [`prop:witness-first-integration`].

Statement
* The admissible interaction and its merged witness envelopes are D and marked (Proposition 5.46 [`prop:witness-first-integration`]).
* The original weight is w. The free-liquid and honeycomb-parity inputs are used for the
  entropy patches. The norm's generator weight c can be any positive value (eq. (5.60) [`eq:single-insertion-norm`]).
* For sufficiently small initial scales the original moving Kasteleyn family is fixed
  and the exterior radius is its support constant times s₀ (the proof of Lemma 5.27 [`lem:moving-first-integration`]).
  The plateau clause identifies the kernel with the retained-field quotient via
  witnessMovingQuotient_eq_unitSpatialOutput_of_plateau_and_unit (Proposition 5.46 [`prop:witness-first-integration`]).
* In WitnessMovingFirstIntegrationBound, the positive spatial exponent and decay constants
  precede temperature, shape, moving member, character, root and threshold (Proposition 5.46 [`prop:witness-first-integration`]).
  The norm sums the scalar coordinate and the torus pattern support includes
  noncontractible witnesses (the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFirstIntegration_fixedWeight_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 < c) :
    ∃ eps > 0, ∀ s₀ : {s : ℝ // 0 < s}, s₀.1 ≤ eps →
      ∀ bStar : ℝ, ∀ hb : 0 < bStar, bStar ≤ eps →
      ∃ hs : s₀.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ cut : TorusFirstStepCutoff,
        cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧
        cut.cutoff.d.1 = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w) * s₀.1 ∧
        let F := kasteleynMovingFastFamily w s₀ bStar hb hs hbsmall
        (∀ z k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
          firstStepFamilyPeriodicExternal w cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) ∧
        ∃ a > 0, WitnessMovingFirstIntegrationBound D marked F cut a c := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let uGram := Real.sqrt (p/16)
  have huGram : 0 < uGram := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨dmax, hdmax, _, hfatChart⟩ :=
    witnessMovingAllFatCharts_of_externalInputs hexistence hparity w c hc.le
  obtain ⟨eps, heps, hcut⟩ :=
    witnessMovingExterior w dmax hdmax
  refine ⟨eps, heps, ?_⟩
  intro s₀ hs₀ bStar hb hbStar
  obtain ⟨hs, hbsmall, cut, hw, hprofile, hd, hdmax', hplateau⟩ := hcut s₀ hs₀ bStar hb hbStar
  let F := kasteleynMovingFastFamily w s₀ bStar hb hs hbsmall
  refine ⟨hs, hbsmall, cut, hw, hprofile, hd, ?_, ?_⟩
  · simpa only [hw] using hplateau
  obtain ⟨Cg, hCg, hgram⟩ := witnessMovingTorus_correctGram F
  obtain ⟨aFat, haFat, haFat₁, hcharts⟩ := hfatChart cut hw hprofile hdmax' Cg hCg
  obtain ⟨ef, Rf, hcharts⟩ := hcharts D.shapeConstant D.shapeConstant_pos
  let c' := c * Real.exp 1
  obtain ⟨aThin, L, haThin, hL, hthinEnv⟩ :=
    witnessMovingOrdinaryChartEnvelope_uniform cut Cg uGram c' (by dsimp [c']; positivity)
  obtain ⟨rowRadius, G, hrowRadius, hG, hrow⟩ := witnessMovingStencilRow_le F
  let radius := min aFat aThin
  have hradius : 0 < radius := lt_min haFat haThin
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
  have hqFat : q ≤ aFat := hqmax.trans (min_le_left _ _)
  have hqThin : q ≤ aThin := hqmax.trans (min_le_right _ _)
  have hq₁ : q ≤ 1 := hqFat.trans haFat₁
  have haRow : 2*a ≤ rowRadius := haRadius.trans (min_le_right _ _)
  let b := u / (16 * G)
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hsmall : 16 * G * b ≤ u := by
    dsimp [b]
    rw [mul_div_cancel₀ _ (show 16 * G ≠ 0 by positivity)]
  let family := TemperatureIndexedFamily.constant D
  obtain ⟨Kt, hKt, hthinRate⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family L (p/16)
    hL (by positivity)
  obtain ⟨Kf, hKf, hfatRate⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope family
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
  let A := (1 - Real.exp (-rate))⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hrate)))
  refine ⟨a, ha, 8*A, rate, by positivity, hrate, ?_⟩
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
  intro ξ hξ T hT hN z y hy d out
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
  obtain ⟨W, B, hinner, hWnorm, hBnorm⟩ := hgram z T y w uGram huGram
  let Wn := fun j => ‖W j‖
  let Bn := fun j => ‖B j‖
  have hwSym : (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights := by
    rw [hw]
    exact kasteleynMovingFastFamily_mu w s₀ bStar hb hs hbsmall z
  have hinner' : ∀ f j, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup F z)
      f j = ⟪W j, B f⟫_ℂ := by simpa only [hw] using hinner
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
    have hdeg : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq₁) hc.le
    have he : ((thinChart P).patchMatrix cut.cutoff.weights y).det = 1 := by
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile cut.cutoff.d.1 q (c * Real.exp q)
      (thinChart P).selected v ((thinChart P).patchMatrix cut.cutoff.weights y).det Wn Bn ≤ _
    rw [he]
    apply (witnessMovingChartEnvelope_mono cut.cutoff cut.profile Γ τ (thinChart P).selected v 1
      cut.cutoff.d.1 Wn Bn q q _ c' le_rfl (by positivity) hdeg).trans
    have h := hthinEnv q hq hqThin Γ τ hτ Wn Bn hWnorm hBnorm (thinChart P).selected (fun _ => rfl) v
    simpa only [(thinChart P).size_eq, rgTorusPatternSize] using h
  have hfatChoose (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        activity P ch (fatCoef P) ≤ Real.exp (-(p/2) * rgTorusPatternSize P) := by
    obtain ⟨ch, hh⟩ := hOrd T (D.bounded_shape T hT) hNo P (C.torus_fat_shape T hT P hP)
    obtain ⟨hdet, hact⟩ := hh y hy0 hy1 hy2
    refine ⟨ch, hdet, hact Wn Bn hWnorm hBnorm q hq hqFat _ ?_⟩
    have hf := (hcoef T hT cut.cutoff.weights y hyall P).2
    rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at hf
    apply hf.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (hordFatSmall.le.trans (min_le_right _ _)) (by positivity)
  let ordChart (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hfatChoose P hP) else thinChart P
  have hordDet (P : RGTorusPattern T) : ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0 := by
    by_cases hP : C.torusFatPart T hT P = 0
    · rw [show ordChart P = thinChart P from dif_neg (not_not.mpr hP)]
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
    · rw [show ordChart P = Classical.choose (hfatChoose P hP) from dif_pos hP]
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
      simpa only [fatAct, ordChart, dif_pos hP] using (Classical.choose_spec (hfatChoose P hP)).2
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
        (8*A) * Real.exp (-rate * max (s : ℝ) (D.fatSize β)) := by
    obtain ⟨mkChart, hmk⟩ := witnessMarkedFatCharts_of_shape D marked β hβ ξ hξ T hT x s hs
      (fun P ch => (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        ∀ v : ℂ, ‖v‖ ≤ Real.exp ((p/32) * (2 * (rgTorusPatternSize P : ℝ))) →
          activity P ch v ≤ Real.exp (-(p/2) * rgTorusPatternSize P)) (by
      intro P hP
      obtain ⟨ch, hd⟩ := hMark T (D.bounded_shape T hT) hNm P hP
      exact ⟨ch, (hd y hy0 hy1 hy2).1, (hd y hy0 hy1 hy2).2 Wn Bn hWnorm hBnorm q hq hqFat⟩)
    let hmkDet := fun P hP => (hmk P hP).1
    let sp := witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s hs cut y C
      ordChart mkChart hordDet hmkDet
    let f := A * Real.exp (-rate * max (s : ℝ) (D.fatSize β))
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
      exact ENNReal.ofReal_le_ofReal
        (torusFirstTrees_thinFatRate_le_of_lower D D.c₀ D.c₀_pos le_rfl w Kt Kf
          hKt.le hKf.le hβ hβone).2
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
    obtain ⟨hunit, hlog, htuple, hnorm⟩ := witnessMovingUnitSpatialKernel_norm_le_of_rates D marked β hβ ξ hξ T hT x s hs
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

end TiltedIsing.Impl.Transfer
end
