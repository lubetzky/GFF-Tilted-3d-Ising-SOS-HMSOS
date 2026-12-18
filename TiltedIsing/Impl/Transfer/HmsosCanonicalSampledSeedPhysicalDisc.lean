-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceConvergence
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalSizeTail
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalBudget
public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCharts
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCovariance
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly
import all TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import Mathlib.Tactic

/-! # A common finite-source disc on the compact moving first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology InnerProductSpace FirstSourceGaussianBanach

/-- The compact physical first step has an absolute connected series for
every source bounded on quotient edges. A second size reserve bounds
the centered exceptional tuples in all output degrees at the same
physical colour probe (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledSourceLog_and_sizeTail_of_cutoffInterval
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
    ∃ ρ η : ℝ, ∃ B : ℝ≥0∞, 0 < ρ ∧ 0 < η ∧ B ≠ ⊤ ∧
      ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : Ξ) (_hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (w : ι) (y : Fin 3 → ℂ), IsUnitTwist y →
        let cut := cutOf w
        ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
          (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
        ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ),
          (∀ e, ‖A e‖ ≤ ρ) → (∀ e ∉ F, A e = 0) →
        let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out F A
        let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
        let log := firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V)
        (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
        ∀ (large : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) → Prop) (m : ℝ),
          (∀ i, large i → m ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)) →
        (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F), if large i then
          ∑ U, ENNReal.ofReal ‖(hmsosSampledUVTupleSource i.2 A - hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
              S.family S.member y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖
          else 0) ≤ ENNReal.ofReal (Real.exp (-η * m)) * (B * (2 * (rgTorusEdgeFamilySupport F).card)) := by
  let uGram := Real.sqrt (p / 16)
  have huGram : 0 < uGram := Real.sqrt_pos.mpr (by positivity)
  have hCg : 0 < 3 * Cfast := by positivity
  obtain ⟨chartRadius, L, hchartRadius, _, hL, hthinEnv, hcharts⟩ :=
    witnessMovingCompactCharts_of_cutoffInterval K weightOf hexistence hparity p M b lo hi c
      (3 * Cfast) hp hM hb hlo hc hCg hmargin hpress hexterior cutOf hcut
  obtain ⟨ef, Rf, hcharts⟩ := hcharts D.shapeConstant D.shapeConstant_pos
  let G := 24 * Real.exp (rowRadius * Real.sqrt 2) * rowMass
  have hG : 0 < G := by dsimp only [G]; positivity
  let η := p / 32
  have hη : 0 < η := by dsimp only [η]; positivity
  have hvη : η + η = p / 16 := by dsimp only [η]; ring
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
  let free := L ^ 2 * 2 * Real.exp (3 * η)
  have hfree : 0 < free := by
    dsimp only [free]
    positivity
  let ρ := min 1 (min (η / 2) (η / (16 * (G + 1) * (3 * free))))
  have hρ : 0 < ρ := lt_min one_pos (lt_min (half_pos hη) (div_pos hη (by positivity)))
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hρη : ρ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hfreeRate : 3 * (L ^ 2 * (2 * ρ) * Real.exp (3 * η)) ≤ η / (16 * (G + 1)) := by
    have hbnd : ρ ≤ η / (16 * (G + 1) * (3 * free)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 16 * (G + 1) * (3 * free) := by positivity
    have hbnd' := (le_div_iff₀ hden).mp hbnd
    apply (le_div_iff₀ (by positivity : 0 < 16 * (G + 1))).mpr
    convert hbnd' using 1
    dsimp only [free]
    ring
  let δCap := η / (8 * (G + 1))
  let δ := ENNReal.ofReal δCap
  let Kfree := ENNReal.ofReal (L ^ 2)
  let Efree := Kfree * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (3 * η))
  have hδCap : 0 ≤ δCap := by dsimp only [δCap]; positivity
  have hreal : 4 * (G * (δCap + 3 * (L ^ 2 * (2 * ρ) * Real.exp (3 * η))) / η) < 1 := by
    have hfree₀ : 0 ≤ L ^ 2 * (2 * ρ) * Real.exp (3 * η) := by positivity
    have ho : δCap * (8 * (G + 1)) = η :=
      div_mul_cancel₀ _ (by positivity)
    have hf := (le_div_iff₀ (show 0 < 16 * (G + 1) by positivity)).mp hfreeRate
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hη).mpr
    nlinarith only [ho, hf, hδCap, hfree₀, hη]
  have hratio : 4 * (ENNReal.ofReal G * (δ + 3 * Efree) / ENNReal.ofReal η) < 1 := by
    have h := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hη,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_add hδCap (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ L ^ 2 * (2 * ρ)),
      ENNReal.ofReal_mul (sq_nonneg L)] at h
    simpa [δ, Efree, Kfree] using h
  let rootMass := (δ + 3 * Efree) / (1 - 4 * (ENNReal.ofReal G * (δ + 3 * Efree) / ENNReal.ofReal η))
  have hRootMass : rootMass ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)⟩)
      (ne_of_gt (tsub_pos_iff_lt.mpr hratio))
  refine ⟨ρ, η / 2, rootMass, hρ, half_pos hη, hRootMass, ?_⟩
  filter_upwards [hthinRate, hfatRate, hsmall, hordFatSmall, hordFatRadius,
    eventually_ge_atTop (1 : ℝ)] with β hthinRate hfatRate hsmall hordFatSmall hordFatRadius hβone
  intro hβ
  let eOrd : {r : ℝ // 0 < r} := ⟨D.epsilon β, D.epsilon_pos β hβ⟩
  let rOrd : {r : ℝ // 0 < r} := ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
  obtain ⟨No, hOrd⟩ := hcharts eOrd rOrd (hordFatSmall.le.trans (min_le_left _ _))
    (by dsimp only [rOrd]; linarith)
  obtain ⟨Nf, hfatRate⟩ := hfatRate hβ
  refine ⟨max No Nf, ?_⟩
  intro ξ hξ T hT hN w y hy cut S hF hbare degree out F A hA hsupp V cov log
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have hy : IsUnitTwist y := ⟨hy0, hy1, hy2⟩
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
    witnessMovingChartActivity cut y 0 c ch v Wn Bn
  have hOrdThin (P : RGTorusPattern T) (v : ℂ) :
      activity P (thinChart P) v ≤ ‖v‖ * L ^ (2 * rgTorusPatternSize P) := by
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    have he : ((thinChart P).patchMatrix cut.cutoff.weights y).det = 1 := by
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile cut.cutoff.d.1 0 c
      (thinChart P).selected v ((thinChart P).patchMatrix cut.cutoff.weights y).det Wn Bn ≤ _
    rw [he]
    have h := hthinEnv w 0 le_rfl hchartRadius.le Γ τ hτ Wn Bn hWnorm hBnorm
      (thinChart P).selected (fun _ => rfl) v
    simpa only [cut, Real.exp_zero, mul_one, (thinChart P).size_eq, rgTorusPatternSize] using h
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
    simpa only [activity, cut, Real.exp_zero, mul_one] using
      hact Wn Bn hWnorm hBnorm 0 le_rfl hchartRadius.le (fatCoef P) hcoefFat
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
  have hroot (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if root ∈ rgTorusPatternSupport P then
        (thinAct P + fatAct P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (η + η))
          (rgTorusPatternSupport P) else 0) ≤ δ := by
    rw [hvη]
    calc
      _ = (∑' P, if root ∈ rgTorusPatternSupport P then thinAct P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16)) (rgTorusPatternSupport P) else 0) +
          (∑' P, if root ∈ rgTorusPatternSupport P then fatAct P *
            TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16)) (rgTorusPatternSupport P) else 0) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun P => ?_
        split_ifs <;> simp only [add_mul, add_zero]
      _ ≤ δt + δf := add_le_add (hthinOrd root) (hfatOrd root)
      _ ≤ ENNReal.ofReal (ordinaryMass β) := by
        dsimp only [δt, δf]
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
      _ ≤ δ := ENNReal.ofReal_le_ofReal hsmall.le
  have hrow' := hrowBound 0 le_rfl (by simpa only [mul_zero] using hrowRadius.le) z T y
  simp only [mul_zero, ← hzCov] at hrow'
  let place {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ) :=
    ENNReal.ofReal (witnessMovingChartActivity cut y 0 c ch z (‖W ·‖) (‖B ·‖))
  let unmarked P := place (ordChart P) (torusFirstStepImageSplitScalar C hT cut y true P) +
    place (thinChart P) (torusFirstStepImageSplitScalar C hT cut y false P)
  have hrootReserved (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if x ∈ rgTorusPatternSupport P then unmarked P *
        rootedTreeExpWeight (ENNReal.ofReal (η + (ρ + η / 2))) (rgTorusPatternSupport P) else 0) ≤ δ := by
    have hr : η + (ρ + η / 2) ≤ η + η := by linarith only [hρη]
    have hsign (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z : ℂ) :
        activity P ch (torusFirstTreesPatchInputSign P * z) = activity P ch z := by
      simp only [activity, witnessMovingChartActivity, witnessMovingChartEnvelope, norm_div,
        norm_mul, torusFirstTreesPatchInputSign, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (ENNReal.tsum_le_tsum fun P => ?_).trans (hroot x)
    by_cases hx : x ∈ rgTorusPatternSupport P
    · simp only [hx, ite_true]
      change (ENNReal.ofReal (activity P (ordChart P) (torusFirstTreesPatchInputSign P * fatCoef P)) +
          ENNReal.ofReal (activity P (thinChart P) (torusFirstTreesPatchInputSign P * thinCoef P))) *
          rootedTreeExpWeight (ENNReal.ofReal (η + (ρ + η / 2))) (rgTorusPatternSupport P) ≤ _
      rw [hsign, hsign]
      rw [firstTreeExpWeight_ofReal (η + (ρ + η / 2)) (by positivity)]
      simp only [firstTreeExpWeight_ofReal (η + η) (by positivity : 0 ≤ η + η)]
      exact mul_le_mul' (add_comm (fatAct P) (thinAct P)).le
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hr (by positivity))))
    · simp [hx]
  have hfree' (e : F) (z : ℂ) : place (thinChart (torusFirstTreesFreeSourcePattern e.val)) z ≤
      Kfree * ENNReal.ofReal ‖z‖ := by
    have h := hOrdThin (torusFirstTreesFreeSourcePattern e.val) z
    rw [torusFirstTrees_freeSourcePattern_size, show 2 * 1 = 2 by decide] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  let k (x z : QuotientHexVertex (rgPeriodLattice T.basis)) :=
    2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
  have hk (x z : QuotientHexVertex (rgPeriodLattice T.basis)) : k x z = k z x :=
    congrArg (2 * ·) (torusFirstTrees_stencilEdge_comm _ _ _ x z)
  have hrootSmall (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if x ∈ rgTorusPatternSupport P then unmarked P *
        rootedTreeExpWeight (ENNReal.ofReal (η + ρ)) (rgTorusPatternSupport P) else 0) ≤ δ := by
    refine (ENNReal.tsum_le_tsum fun P => ?_).trans (hrootReserved x)
    split_ifs
    · rw [firstTreeExpWeight_ofReal (η + ρ) (by positivity),
        firstTreeExpWeight_ofReal (η + (ρ + η / 2)) (by positivity)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by gcongr; linarith only [hη])))
    · rfl
  have hratioSmall : 4 * (ENNReal.ofReal G * (δ + 3 *
      (Kfree * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * η)))) /
      ENNReal.ofReal η) < 1 := by
    refine lt_of_le_of_lt ?_ hratio
    dsimp only [Efree]
    gcongr
    linarith only [hη]
  have hsum := (S.sourceLog_summable_of_chartRates D β hβ ξ hξ hT C cut hy hbare ordChart hordDet
    c η ρ hc hη hρ.le hρ₁ out F A hA W B hinner'
    (ENNReal.ofReal G) δ Kfree ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hrow' hrootSmall hfree' hratioSmall).1
  refine ⟨hsum, ?_⟩
  intro large m hlarge
  let sat (_ : RGTorusEdgeOrbit T) := (ρ : ℂ)
  have hsat (e : RGTorusEdgeOrbit T) : ‖sat e‖ ≤ ρ := by
    simp [sat, Complex.norm_real, abs_of_nonneg hρ.le]
  let interaction P := unmarked P * ENNReal.ofReal (Real.exp
    (ρ * (rgTorusPatternSupport P).card))
  let activity := torusFirstTreesCombinedActivity (F := F) cut.cutoff.weights y sat interaction Kfree
  let interactionPlus P := unmarked P * ENNReal.ofReal (Real.exp
    ((ρ + η / 2) * (rgTorusPatternSupport P).card))
  let Kplus := Kfree * ENNReal.ofReal (Real.exp η)
  have hrootPlus (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' P, if x ∈ rgTorusPatternSupport P then interactionPlus P *
        rootedTreeExpWeight (ENNReal.ofReal η) (rgTorusPatternSupport P) else 0) ≤ δ := by
    refine le_trans (le_of_eq (tsum_congr fun P => ?_)) (hrootReserved x)
    split_ifs
    · dsimp only [interactionPlus]
      rw [firstTreeExpWeight_ofReal η hη.le, firstTreeExpWeight_ofReal _ (by positivity),
        mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring
    · rfl
  have hact (p : TorusFirstTreesInput T F) :
      ENNReal.ofReal (Real.exp (η / 2 * (torusFirstTreesInputSupport p).card)) * activity p =
        torusFirstTreesCombinedActivity (F := F) cut.cutoff.weights y sat interactionPlus Kplus p := by
    cases p with
    | inl P =>
      simp only [activity, interactionPlus, interaction, torusFirstTreesCombinedActivity,
        torusFirstTreesInputSupport]
      rw [mul_left_comm,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 4
      ring
    | inr e =>
      simp only [activity, torusFirstTreesCombinedActivity, torusFirstTreesInputSupport,
        Kplus, edgeSupport_card, Nat.cast_ofNat, show η / 2 * 2 = η by ring]
      ac_rfl
  have hEfree : Kplus * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * η)) = Efree := by
    dsimp only [Kplus, Efree]
    rw [mul_right_comm Kfree, mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, show η + 2 * η = 3 * η by ring, ← mul_assoc]
  have hR x : firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η / 2 * (torusFirstTreesInputSupport p).card)) * activity p)
      k x ≤ rootMass := by
    simp_rw [hact]
    have hh := torusFirstTrees_combinedRootedSeries_le_of_interactionRooted F cut.cutoff.weights y
      hyall sat ρ hρ.le hρ₁ (fun e _ => hsat e) interactionPlus k η hη (ENNReal.ofReal G) δ Kplus
      hrow' hrootPlus x
    simpa only [hEfree, rootMass] using hh
  exact hmsosSampledUVProjectedTorus_sizeTail_le_of_chartReserve β ξ hT S cut c ρ out F A hA hρ.le
    hsupp activity k hk (η / 2) m (half_pos hη).le rootMass hR large hlarge
    (S.sourceTuple_mass_le_of_chartRates D β hβ ξ hξ hT C cut hy hbare ordChart hordDet
      c ρ hc hρ.le out F sat hsat W B hinner' Kfree hfree')

end TiltedIsing.Impl.Transfer
