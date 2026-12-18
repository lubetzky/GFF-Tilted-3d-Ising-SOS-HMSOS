-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusExceptionalMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportWeight
public import TiltedIsing.Impl.Transfer.WitnessMovingAllFatCharts
import TiltedIsing.Impl.Transfer.WitnessMovingStencilRow
import TiltedIsing.Impl.Transfer.WitnessMovingTorusGram
import TiltedIsing.Impl.RG.TorusFirstTreesCenteredAssembly
import Mathlib.Tactic

/-! # The all-output exceptional moving torus estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology InnerProductSpace

/-- For the actual moving physical first integration, the exceptional
input tuples contribute an exponentially small volume-normalized
positive-degree mass with an exterior diameter weight. Each tuple retains the logarithmic factorial
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingTorusExceptionalWeightedMass_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ dmax > 0, witnessMovingFatCutoffCap (freeDimerPressure w) c ≤ dmax ∧
    ∀ (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ (F : DressedDispersionSourceFastFamily),
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = F →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (a : ℝ) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let X (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT w y p *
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
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let uGram := Real.sqrt (p/16)
  have huGram : 0 < uGram := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨dmax, hdmax, hcap, hfatChart⟩ :=
    witnessMovingAllFatCharts_of_externalInputs hexistence hparity w c hc
  refine ⟨dmax, hdmax, hcap, ?_⟩
  intro cut hw hprofile hdmax' F
  obtain ⟨Cg, hCg, hgram⟩ := witnessMovingTorus_correctGram F
  obtain ⟨aFat, haFat, haFat₁, hcharts⟩ := hfatChart cut hw hprofile hdmax' Cg hCg
  obtain ⟨ef, Rf, hcharts⟩ := hcharts D.shapeConstant D.shapeConstant_pos
  let c' := c * Real.exp 1
  obtain ⟨aThin, L, haThin, hL, hthinEnv⟩ :=
    witnessMovingOrdinaryChartEnvelope_uniform cut Cg uGram c' (by dsimp [c']; positivity)
  obtain ⟨rowRadius, G, hrowRadius, hG, hrow⟩ := witnessMovingStencilRow_le F
  let η := p / 64
  let s := min (min (aFat / 2) (aThin / 2)) (min (rowRadius / 2) (p / 192))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hs : 0 < s := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hsFat : 2 * s ≤ aFat := by
    have h := (min_le_left _ _ : s ≤ min (aFat / 2) (aThin / 2)).trans (min_le_left _ _)
    linarith
  have hsThin : 2 * s ≤ aThin := by
    have h := (min_le_left _ _ : s ≤ min (aFat / 2) (aThin / 2)).trans (min_le_right _ _)
    linarith
  have hsRow : 2 * s ≤ rowRadius := by
    have h := (min_le_right _ _ : s ≤ min (rowRadius / 2) (p / 192)).trans (min_le_left _ _)
    linarith
  have hvη : η + η + 6 * s ≤ p / 16 := by
    have h := (min_le_right _ _ : s ≤ min (rowRadius / 2) (p / 192)).trans (min_le_right _ _)
    dsimp only [η]
    linarith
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
  have hsmall := (tendsto_order.mp hdecay).2 (η / (8 * (G + 1))) (by positivity)
  have hordFatSmall := (tendsto_order.mp D.epsilon_tendsto_zero).2 (min ef.1 (p / 32))
    (lt_min ef.2 (by positivity))
  have hordFatRadius := D.fatRadius_tendsto_top.eventually_ge_atTop (2 * Rf.1)
  refine ⟨4 * (Kt + Kf), decayRate, η, s, by positivity, hdecayRate, hη, hs, ?_⟩
  filter_upwards [hthinRate, hfatRate, hsmall, hordFatSmall, hordFatRadius,
    eventually_ge_atTop (1 : ℝ)] with β hthinRate hfatRate hsmall hordFatSmall hordFatRadius hβone
  intro hβ
  let eOrd : {r : ℝ // 0 < r} := ⟨D.epsilon β, D.epsilon_pos β hβ⟩
  let rOrd : {r : ℝ // 0 < r} := ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) two_pos⟩
  obtain ⟨No, hOrd⟩ := hcharts eOrd rOrd (hordFatSmall.le.trans (min_le_left _ _))
    (by dsimp only [rOrd]; linarith)
  obtain ⟨Nf, hfatRate⟩ := hfatRate hβ
  refine ⟨max No Nf, ?_⟩
  intro ξ hξ T hT hN y hy0 hy1 hy2 S hF hbare a d out I X coeffMass
  subst F
  have hNo := (le_max_left No Nf).trans hN
  have hNf := (le_max_right No Nf).trans hN
  have hyall : ∀ i, ‖y i‖ = 1 := by
    intro i
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  obtain ⟨W, B, hinner, hWnorm, hBnorm⟩ := hgram S.member T y w uGram huGram
  let Wn := fun j => ‖W j‖
  let Bn := fun j => ‖B j‖
  have hinner' : ∀ f j, witnessMovingCorrectedCovariance T y cut.cutoff.weights
      (sourceFastSetup S.family S.member) f j = ⟪W j, B f⟫_ℂ := by simpa only [hw] using hinner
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
    have hdeg : c * Real.exp (2 * s) ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsFat.trans haFat₁)) hc
    have he : ((thinChart P).patchMatrix cut.cutoff.weights y).det = 1 := by
      simp only [thinChart, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile cut.cutoff.d.1 (2 * s) (c * Real.exp (2 * s))
      (thinChart P).selected v ((thinChart P).patchMatrix cut.cutoff.weights y).det Wn Bn ≤ _
    rw [he]
    apply (witnessMovingChartEnvelope_mono cut.cutoff cut.profile Γ τ (thinChart P).selected v 1
      cut.cutoff.d.1 Wn Bn (2 * s) (2 * s) (c * Real.exp (2 * s)) c' le_rfl (by positivity) hdeg).trans
    have h := hthinEnv (2 * s) (by positivity) hsThin Γ τ hτ Wn Bn hWnorm hBnorm (thinChart P).selected (fun _ => rfl) v
    simpa only [(thinChart P).size_eq, rgTorusPatternSize] using h
  have hfatChoose (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        activity P ch (fatCoef P) ≤ Real.exp (-(p/2) * rgTorusPatternSize P) := by
    obtain ⟨ch, hh⟩ := hOrd T (D.bounded_shape T hT) hNo P (C.torus_fat_shape T hT P hP)
    obtain ⟨hdet, hact⟩ := hh y hy0 hy1 hy2
    have hcoefFat : ‖fatCoef P‖ ≤ Real.exp (p / 32 * (2 * (rgTorusPatternSize P : ℝ))) := by
      have hf := (hcoef T hT cut.cutoff.weights y hyall P).2
      rw [rgTorusPatternSupport_card, Nat.cast_mul, Nat.cast_ofNat] at hf
      apply hf.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (hordFatSmall.le.trans (min_le_right _ _)) (by positivity)
    refine ⟨ch, hdet, ?_⟩
    exact hact Wn Bn hWnorm hBnorm (2 * s) (by positivity) hsFat (fatCoef P) hcoefFat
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
        exact ENNReal.ofReal_le_ofReal
          (torusFirstTrees_thinFatRate_le_of_lower D D.c₀ D.c₀_pos le_rfl w Kt Kf
            hKt.le hKf.le hβ hβone).2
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
  have hrow' := hrow s hs.le hsRow S.member T y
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

/-- For the actual moving physical first integration, the exceptional
input tuples contribute an exponentially small volume-normalized
positive-degree mass. Each tuple retains the logarithmic factorial
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingTorusExceptionalMass_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ dmax > 0, ∀ (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ (F : DressedDispersionSourceFastFamily),
    ∃ (B b η : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = F →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ (a : ℝ) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T ∅)
    let X (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
        out (torusFirstTreesInputPattern p)
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT w y p *
          torusFirstTreesInputSourceFactor (fun _ => 0) p)
    let coeffMass (i : I) := ∑ U : Finset (Fin (2 * d)), if U.Nonempty then
      ENNReal.ofReal ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T S.family S.member y)
          (fun j => X (i.2 j)))‖ else 0
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑' i : I, if torusFirstStepImageTorusLarge T a i then
        coeffMass i / ((i.1 + 1).factorial : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
  obtain ⟨dmax, hdmax, _, hbound⟩ := lastMode_movingTorusExceptionalWeightedMass_of_externalInputs
    D hexistence hparity w c hc
  refine ⟨dmax, hdmax, ?_⟩
  intro cut hw hp hd F
  obtain ⟨B, b, η, s, hB, hb, hη, hs, hbound⟩ := hbound cut hw hp hd F
  refine ⟨B, b, η, hB, hb, hη, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN y hy₀ hy₁ hy₂ S hF hbare a d out I X coeffMass
  refine le_trans ?_ (hbound ξ hξ T hT hN y hy₀ hy₁ hy₂ S hF hbare a out)
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs with hi
  · apply ENNReal.div_le_div_right
    apply Finset.sum_le_sum
    intro U _
    split_ifs with hU
    · apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
    · exact bot_le
  · exact bot_le

end TiltedIsing.Impl.Transfer
