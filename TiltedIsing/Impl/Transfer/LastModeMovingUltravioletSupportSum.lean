-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportWeight
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNormalization
public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Support-tree majorant of the actual moving ultraviolet Taylor orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal FirstSourceGaussianBanach InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- The spatial norm of the actual moving ultraviolet Taylor order is
bounded by the physical support-tree sum with its original factorial
and one division by the quotient volume. The common representative
scale absorbs the degree weights (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletChartMass_le_splitSupportSum_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (r : ℕ) (hβ : β ∈ D.betaRange) (hξ : ξ ∈ D.parameterRange)
    (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, split.torusFatPart T hT P ≠ 0 →
      ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (hw : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (p : Fin 2 → ℝ × ℝ) (κ ρ s ε : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hscale : 2 * ρ * Real.sqrt s ≤ c) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let flavorTwist := finiteVolumeBBFFlavorTwist p τ
    let log := S.ultravioletSiteLog β ξ hT cut c out (r + 1)
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let b j := (out j).2
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γm)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let scale j := if b j then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff U := (monomialBasis d).coord U log * ∏ i, scale (U.orderEmbOfFin rfl i)
    let a := 2 * κ * Real.sqrt s
    let thinCoef P := torusFirstTreesPatchInputSign P *
      rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split cut.cutoff.weights y P
    let fatCoef P := torusFirstTreesPatchInputSign P *
      rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split cut.cutoff.weights y P
    let H := WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) × Lp ℂ 2 (witnessMovingGridMeasure T y))
    ∀ (W : HexCoord → H) (B : CorrectGramBlackForm → H),
      (∀ form u, witnessMovingCorrectedCovariance T y cut.cutoff.weights
        (sourceFastSetup S.family S.member) form u = ⟪W u, B form⟫_ℂ) →
    let activity (P : RGTorusPattern T) :=
      witnessMovingChartPlace cut y a ε c (fun u => ‖W u‖) (fun f => ‖B f‖)
          (TorusFirstTreesInputChart.ordinary P) (thinCoef P) +
        witnessMovingChartPlace cut y a ε c (fun u => ‖W u‖) (fun f => ‖B f‖)
          (fatChart P) (fatCoef P)
    let edge i j := 2 * torusFirstTreesStencilEdge Γ (2 * a)
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) i j
    finiteVolumeJetRowNorm Γm (lastModeUltravioletRelativeRows Γm flavorTwist
        (lastModeUltravioletMeanRows Γm (lastMode_ultravioletGroupedSiteRows b x coeff))) κ ρ s ≤
      ENNReal.ofReal ((Fintype.card (HexCoord ⧸ Γm) : ℝ)⁻¹ *
          ((r + 1).factorial : ℝ)⁻¹ * (s ^ 2)⁻¹) *
        ∑ f : Fin (r + 1) → RGTorusPattern T,
          firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (f v))
            (activity ∘ f) edge id := by
  intro Γ Γm τ flavorTwist log x b volume nsite fourier rB rW scale coeff a thinCoef fatCoef H W B hrep activity edge
  have hτ (v : Fin 2) (u : ℤ × ℤ) : ‖flavorTwist v u‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel v) (p v) u *
      (torusFirstStepOrientationCharacter y)⁻¹ u‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hmass := lastMode_ultravioletChartMass_le Γm flavorTwist hτ b x coeff κ ρ s hρ hs
  rw [lastMode_ultravioletEngineeringMass_eq Γm x (fun U => ‖coeff U‖)
    (fun _ => norm_nonneg _) _ κ ρ s (by positivity) hρ hs] at hmass
  let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let coef := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y
  have hsplit P : thinCoef P + fatCoef P = coef P := by
    dsimp only [thinCoef, fatCoef, coef, witnessOrdinaryCoef, rgTorusLabelledThinCoefficient,
      rgTorusLabelledFatCoefficient, rgTorusLabelledCoefficient]
    rw [← mul_add, ← add_mul, ← Complex.ofReal_add, split.torus_thin_part_definition,
      split.torus_fat_part_definition, rgSplitFatCoefficient, add_sub_cancel]
  let X P := torusFirstTreesPhysicalSiteInput cut y rB rW out P (coef P)
  let term (f : Fin (r + 1) → RGTorusPattern T) (U : Finset (Fin (2 * d))) :=
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant G (X ∘ f))‖
  have hX : (∑ P, X P) = witnessSpatialInteraction D β ξ hT cut y c out := by
    rw [witnessSpatialInteraction_eq_sum]
    exact Finset.sum_congr rfl fun P _ => torusFirstTreesPhysicalSiteInput_eq_smul cut y rB rW out P (coef P)
  have hlog := (firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) G X).symm
  rw [hX] at hlog
  change log = _ at hlog
  have hn (U : Finset (Fin (2 * d))) :
      ‖(monomialBasis d).coord U log‖ ≤ ((r + 1).factorial : ℝ)⁻¹ * ∑ f, term f U := by
    rw [hlog, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    exact le_rfl
  have hcoeff (U : Finset (Fin (2 * d))) :
      ‖coeff U‖ ≤ (((r + 1).factorial : ℝ)⁻¹ * ∑ f, term f U) * |c|⁻¹ ^ U.card := by
    by_cases hzero : (monomialBasis d).coord U log = 0
    · change ‖(monomialBasis d).coord U log * _‖ ≤ _
      rw [hzero, zero_mul, norm_zero]
      dsimp only [term]
      positivity
    · have hb := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut c out (r + 1) U hzero
      change ‖(monomialBasis d).coord U log * _‖ ≤ _
      rw [norm_mul, norm_prod, lastMode_ultravioletWordScale_norm y cut c out U hb]
      exact mul_le_mul_of_nonneg_right (hn U) (by positivity)
  let M (U : Finset (Fin (2 * d))) := torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image out)
  have hweight (U : Finset (Fin (2 * d))) :
      Real.exp (κ * Real.sqrt (s * lastModeOutputDiameter Γm x U)) ≤ Real.exp (a * M U) := by
    obtain ⟨hM, hb⟩ := lastMode_outputDiameter_le_physicalTreeLength T out U
    change 0 ≤ M U at hM
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_mul hs.le]
    have hd := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hM] at hd
    have hr : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr] at hd
    calc
      _ ≤ κ * (Real.sqrt s * (2 * M U)) := by gcongr
      _ = _ := by dsimp only [a]; ring
  let fct : ℝ := ((r + 1).factorial : ℝ)⁻¹
  let normWeight (f : Fin (r + 1) → RGTorusPattern T) (U : Finset (Fin (2 * d))) :=
    term f U * Real.exp (a * M U)
  have hnW (f) (U) : 0 ≤ normWeight f U := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  let pref : ℝ := (Fintype.card (HexCoord ⧸ Γm) : ℝ)⁻¹ * fct * (s ^ 2)⁻¹
  refine hmass.trans ?_
  calc
    _ ≤ ENNReal.ofReal (pref * ∑ f, ∑ U, normWeight f U) := by
      apply ENNReal.ofReal_le_ofReal
      let invV : ℝ := (Fintype.card (HexCoord ⧸ Γm) : ℝ)⁻¹
      have hpref : pref * (∑ f, ∑ U, normWeight f U) =
          invV * ∑ U, (fct * (s ^ 2)⁻¹) * ∑ f, normWeight f U := by
        rw [Finset.sum_comm, ← Finset.mul_sum]
        dsimp only [pref, invV]
        ring
      rw [hpref]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro U _
      split_ifs
      · have hnU : 0 ≤ ∑ f, term f U := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        calc
          _ ≤ (2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) *
                Real.exp (κ * Real.sqrt (s * lastModeOutputDiameter Γm x U)) *
                ((fct * ∑ f, term f U) * |c|⁻¹ ^ U.card) :=
            mul_le_mul_of_nonneg_left (hcoeff U) (by positivity)
          _ = fct * ((2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) * |c|⁻¹ ^ U.card *
                (Real.exp (κ * Real.sqrt (s * lastModeOutputDiameter Γm x U)) * ∑ f, term f U)) := by ring
          _ ≤ fct * ((s ^ 2)⁻¹ * (Real.exp (a * M U) * ∑ f, term f U)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul
              (lastMode_ultravioletDegreeWeight_le s ρ c hs hρ.le hc hscale U.card)
              (mul_le_mul_of_nonneg_right (hweight U) hnU)
              (mul_nonneg (Real.exp_nonneg _) hnU) (by positivity)
          _ = _ := by
            simp only [normWeight, Finset.mul_sum]
            ac_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hnW f U)
    _ = ENNReal.ofReal pref * ∑ f, ∑ U, ENNReal.ofReal (normWeight f U) := by
      rw [ENNReal.ofReal_mul (by dsimp only [pref, fct]; positivity),
        ENNReal.ofReal_sum_of_nonneg (fun f _ => Finset.sum_nonneg fun U _ => hnW f U)]
      simp only [ENNReal.ofReal_sum_of_nonneg (fun U _ => hnW _ U)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply Finset.sum_le_sum
      intro f _
      let charts (channel : Bool) (v : Fin (r + 1)) :=
        if channel then TorusFirstTreesInputChart.ordinary (f v) else fatChart (f v)
      let scalars (channel : Bool) (v : Fin (r + 1)) :=
        if channel then thinCoef (f v) else fatCoef (f v)
      have hdet' (channel : Bool) (v : Fin (r + 1)) (hnz : scalars channel v ≠ 0) :
          ((charts channel v).patchMatrix cut.cutoff.weights y).det ≠ 0 := by
        cases channel
        · apply hdet
          intro hzero
          apply hnz
          simp [scalars, fatCoef, rgTorusLabelledFatCoefficient, hzero]
        · simp [charts, TorusFirstTreesInputChart.ordinary_patchMatrix]
      have htuple := witnessMovingSiteTuple_split_le_of_bareSymbol T cut S.family S.member hw f
        charts scalars y hy0 hy1 hy2 a ε c (by dsimp only [a]; positivity) hε hc.le
        out ∅ (by simp) hdet' W B hrep
      simpa only [Finset.empty_union, charts, scalars, Bool.false_eq_true, ite_true, ite_false,
        hsplit, normWeight, term, M, G, X, Function.comp_def, activity,
        witnessMovingChartPlace, edge] using htuple

end TiltedIsing.Impl.Transfer
