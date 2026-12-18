-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialKernel
public import TiltedIsing.Impl.Transfer.WitnessInsertionSmallnessCore
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Rooted tree estimate for the normalized matched witness insertion -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge Dimers MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace FirstSourceGaussianBanach

noncomputable section

/-- Every joint cumulant of the pattern inputs has vanishing odd coordinates. -/
private theorem witnessPatternCumulant_coord_odd_for_covariance {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {V : Type*} [Fintype V] [LinearOrder V] (p : V → RGTorusPattern T)
    (U : Finset (Fin (2 * d))) (hU : Odd U.card) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant
      C
      (fun v => witnessPatternInput cut y c out (p v))) = 0 := by
  set κ := gaussianCovarianceJointCumulant C (fun v => witnessPatternInput cut y c out (p v))
  have hinv (v : V) : ExteriorAlgebra.map (torusTotalColourMap _ out (-1))
      (witnessPatternInput cut y c out (p v)) = witnessPatternInput cut y c out (p v) :=
    torusPhysicalSiteInput_colourInvariant cut y _ _ out (-1) (by norm_num) (p v) 1
  have hnat := gaussianCovarianceJointCumulant_map_of_functional C
    (torusTotalColourMap _ out (-1)) (gaussianDiagonalScale (torusOutColourWeights out (-1)))
    (torusExternalCovarianceFunctional_colourMap C out (-1) (by norm_num))
    (fun v => witnessPatternInput cut y c out (p v))
  simp only [hinv] at hnat
  have hc := congrArg ((monomialBasis d).coord U) hnat
  rw [initialEndpoint_diagonal_coordinate] at hc
  have hw : (∏ j ∈ U, torusOutColourWeights out (-1) j) = -1 := by
    have : ∀ j ∈ U, torusOutColourWeights out (-1) j = -1 := by
      intro j _
      unfold torusOutColourWeights
      split_ifs <;> norm_num
    rw [Finset.prod_congr rfl this, Finset.prod_const, hU.neg_one_pow]
  change (monomialBasis d).coord U κ = _ * (monomialBasis d).coord U κ at hc
  rw [hw] at hc
  linear_combination hc / 2

/-- Absolute summability before regrouping the moving ordinary logarithm by order.
The tuple series is the one used in the ultraviolet vacuum comparison. -/
@[expose] def WitnessMovingOrdinaryTupleSummable {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) : Prop :=
  ∀ U : Finset (Fin (2 * d)),
    Summable (fun i : FirstTreeInputTupleIndex (RGTorusPattern T) =>
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
        (witnessMovingPhysicalSiteCovariance T F z y) (fun v =>
          witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (i.2 v) •
            witnessPatternInput cut y c out (i.2 v))) / ((i.1 + 1).factorial : ℂ)‖)

set_option backward.isDefEq.respectTransparency false in
/-- The once-marked tree estimate with the matched covariance (the proof of Proposition 5.46 [`prop:witness-first-integration`]).
The same absolute series controls the zero-source logarithm, hence the normalized
kernel is defined by division by a unit. The unmarked logarithm retains
its coordinate summability for the last-mode ultraviolet readout. -/
theorem witnessMovingUnitSpatialKernel_norm_le_of_rates {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1)
    (hy2 : ‖y 2‖ = 1)
    (F : DressedDispersionSourceFastFamily)
    (z₀ : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hw : (sourceFastSetup F z₀).mu = kasteleynSymbol cut.cutoff.weights)
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (W : HexCoord → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (B : CorrectGramBlackForm → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (hrep : ∀ form b, witnessMovingCorrectedCovariance T y cut.cutoff.weights (sourceFastSetup F z₀)
      form b = ⟪W b, B form⟫_ℂ)
    (u : ℝ) (hu : 0 < u) (G δo δm lam : ℝ≥0∞) (hlam0 : lam ≠ 0) (hlam : lam ≠ ⊤)
    (hrow : ∀ a, (∑' b, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T) a b) ≤ G)
    (ho : ∀ z, (∑' P, if z ∈ rgTorusPatternSupport P then
        sp.movingOrdPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P) else 0) ≤ δo)
    (hm : (∑' P, sp.movingMarkPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
        (rgTorusPatternSupport P)) ≤ δm)
    (hfin : (δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u)) ≠ ⊤)
    :
    IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z₀ y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) ∧
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F z₀ y))
        (witnessSpatialInteraction D β ξ hT cut y c out)) j)‖)) ∧
    WitnessMovingOrdinaryTupleSummable D β ξ hT F z₀ cut y c out ∧
    ENNReal.ofReal (singleInsertionNorm out s c x
        (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s' hs' F z₀ cut y c out)) ≤
      lam⁻¹ * ((δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u))) := by
  set C := witnessMovingPhysicalSiteCovariance T F z₀ y with hC
  set wI := witnessPatternInput cut y c out with hwI
  set α := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y with hα
  set bM := witnessMarkedCoef D marked β hβ ξ hξ T hT x s' hs' cut.cutoff.weights y with hbM
  set k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) →
      ℝ≥0∞ := fun a b => 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (witnessMovingFastQuotient F z₀ y ∘ torusFirstStepModeQuotientEquiv T) a b with hkdef
  have hk : ∀ a b, k a b = k b a := fun a b => by
    simp only [k, torusFirstTrees_stencilEdge_comm]
  set o := sp.movingOrdPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) with ho_def
  set μ := sp.movingMarkPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) with hμ_def
  set Φ := (δo + lam * δm) / (1 - 4 * (G * (δo + lam * δm) / ENNReal.ofReal u)) with hΦ
  set ℓ : Finset (Fin (2 * d)) → ℝ := fun U => Real.exp (s * torusFirstTreesQuotientTreeLength
    (rgPeriodLattice T.basis) Prod.fst (insert x (U.image out))) with hℓ
  -- the selected tuple bound with no marks, one coordinate at a time
  have hcoordS {r : ℕ} (p : Fin (r + 1) → RGTorusPattern T) (S : Finset (Fin (r + 1)))
      (U : Finset (Fin (2 * d))) :
      ENNReal.ofReal ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (fun v => (if v ∈ S then bM (p v) else α (p v)) • wI (p v)))‖ ≤
      firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
        (fun v => if v ∈ S then μ (p v) else o (p v)) k id := by
    refine le_trans ?_ (witnessMovingSelectedTuple_le_of_bareSymbol F z₀ hw sp hy0 hy1 hy2 s ε c hs hε hc.le out W B hrep
      p S ∅ (fun z hz => absurd hz (Finset.notMem_empty z)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun U => ENNReal.ofReal (‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C
        (fun v => (if v ∈ S then bM (p v) else α (p v)) • wI (p v)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (∅ ∪ U.image out)))) (fun _ _ => bot_le) (Finset.mem_univ U))
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hs (quotientTreeLength_nonneg' _ _ _))))
  -- the majorant of the marked expansion at radius `λ`
  set r₀ := lam.toReal with hr₀_def
  have hr₀ : 0 < r₀ := ENNReal.toReal_pos hlam0 hlam
  have hmaj : ∀ U : Finset (Fin (2 * d)),
      Summable (fun i : FirstTreeInputTupleIndex (RGTorusPattern T) =>
        (∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ)) := by
    intro U
    have hnn (i : FirstTreeInputTupleIndex (RGTorusPattern T)) : 0 ≤ (∏ v, (‖α (i.2 v)‖ +
        r₀ * ‖bM (i.2 v)‖)) * ‖(monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ) := by
      positivity
    have hpt (i : FirstTreeInputTupleIndex (RGTorusPattern T)) :
        ENNReal.ofReal ((∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ)) ≤
        (∑ S : Finset (Fin (i.1 + 1)), lam ^ S.card *
          firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
            (fun v => if v ∈ S then μ (i.2 v) else o (i.2 v)) k id) *
          ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
      rw [prod_norm_add_mul_coord C (fun v => wI (i.2 v)) (fun v => α (i.2 v))
        (fun v => bM (i.2 v)) r₀ U, div_eq_mul_inv,
        ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine mul_le_mul' (Finset.sum_le_sum fun S _ => ?_) ?_
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr₀.le, hr₀_def,
          ENNReal.ofReal_toReal hlam]
        exact mul_le_mul_of_nonneg_left (hcoordS i.2 S U) bot_le
      · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    have hsum : (∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), ENNReal.ofReal
        ((∏ v, (‖α (i.2 v)‖ + r₀ * ‖bM (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun v => wI (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ))) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.natCast_ne_top
        (Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis))))) ?_
      refine (ENNReal.tsum_le_tsum hpt).trans ?_
      rw [ENNReal.tsum_sigma']
      have hser := markedSubsetSeries_le (fun P : RGTorusPattern T => rgTorusPatternSupport P)
        rgTorusPatternSupport_nonempty' o μ k hk u hu G δo δm hrow (fun z => by convert ho z) hm lam
      simp only [div_eq_mul_inv] at hser
      refine le_of_eq_of_le ?_ hser
      refine tsum_congr fun r => ?_
      dsimp only
      rw [ENNReal.tsum_mul_right]
    have hs := ENNReal.summable_toReal hsum
    simp only [ENNReal.toReal_ofReal (hnn _)] at hs
    exact hs
  have hzero : ∀ U : Finset (Fin (2 * d)),
      Summable (fun i : FirstTreeInputTupleIndex (RGTorusPattern T) =>
        ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
          (fun v => α (i.2 v) • wI (i.2 v))) / ((i.1 + 1).factorial : ℂ)‖) := by
    intro U
    apply (hmaj U).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul, norm_div,
      norm_mul, norm_prod, Complex.norm_natCast]
    gcongr with v _
    exact le_add_of_nonneg_right (mul_nonneg hr₀.le (norm_nonneg _))
  let X (P : RGTorusPattern T) := α P • wI P
  have hsum : (∑ P, X P) = witnessSpatialInteraction D β ξ hT cut y c out :=
    (witnessSpatialInteraction_eq_sum D β ξ hT cut y c out).symm
  let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ P, X P)
  have hlog (U : Finset (Fin (2 * d))) :
      Summable (fun j => ‖(monomialBasis d).coord U
        (firstSourceOrdinaryLogCoefficient moment j)‖) := by
    have horder (j : ℕ) :
        (monomialBasis d).coord U (firstSourceOrdinaryLogCoefficient moment (j + 1)) =
          ∑ p : Fin (j + 1) → RGTorusPattern T, (monomialBasis d).coord U
            (gaussianCovarianceJointCumulant C (fun v => X (p v))) / ((j + 1).factorial : ℂ) := by
      have he := congrArg ((monomialBasis d).coord U)
        (firstSourceGaussianTupleCumulant_log_coefficient (m := j + 1) C X)
      simp only [map_sum, map_smul, smul_eq_mul] at he
      rw [← he]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_eq_mul_inv, mul_comm]
    have h := firstSource_finite_order_norm_summable _ (hzero U)
    apply (summable_nat_add_iff 1).mp
    simpa only [horder] using h
  have he := (firstSourceGaussian_exp_log_of_coordinates C (∑ P, X P) hlog).symm
  rw [hsum] at he
  have hunit : IsUnit (externalCovarianceFunctional C
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) := by
    rw [he]
    let +nondep : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.isUnit_exp _
  have hlog' (U : Finset (Fin (2 * d))) :
      Summable (fun j => ‖(monomialBasis d).coord U
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (externalCovarianceFunctional C) (witnessSpatialInteraction D β ξ hT cut y c out)) j)‖) := by
    simpa only [moment, hsum] using hlog U
  refine ⟨hunit, hlog', hzero, ?_⟩
  have hK : witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s' hs' F z₀ cut y c out =
      markedConnectedKernel C wI α bM := by
    have hmarked := gaussian_markedExpansion C wI α bM
      (witnessPatternInput_commute cut y c out)
      (fun i U hU => witnessPatternCumulant_coord_odd_for_covariance cut y c out C i.2 U hU)
      r₀ hr₀ hmaj
    change (∑ P, α P • wI P) = witnessSpatialInteraction D β ξ hT cut y c out at hsum
    rw [hsum, ← witnessSpatialInsertion_eq_sum] at hmarked
    change Ring.inverse (externalCovarianceFunctional C
        (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))) *
      externalCovarianceFunctional C (witnessSpatialInsertion D marked β hβ ξ hξ T hT x s' hs'
        cut y c out * NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)) = _
    rw [hmarked, ← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]
  have hnorm := singleInsertionNorm_unitScale_le out s c hs hc x
    (witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s' hs' F z₀ cut y c out)
  rw [hK] at hnorm
  change ENNReal.ofReal (singleInsertionNorm out s c x (ExteriorAlgebra.map
    (gaussianDiagonalScale fun _ : Fin (2 * d) => (c : ℂ)⁻¹)
    (witnessMovingSpatialKernel D marked β hβ ξ hξ T hT x s' hs' F z₀ cut y c out))) ≤ _
  rw [hK]
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun U _ => by positivity)]
  -- the slot-`j` cumulant terms
  let g (U : Finset (Fin (2 * d))) (i : FirstTreeInputTupleIndex (RGTorusPattern T))
      (j : Fin (i.1 + 1)) : ℝ≥0∞ :=
    ENNReal.ofReal (‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (fun v => (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) •
        wI (i.2 v)))‖ * ℓ U)
  have hU (U : Finset (Fin (2 * d))) :
      ENNReal.ofReal (‖(monomialBasis d).coord U (markedConnectedKernel C wI α bM)‖ * ℓ U) ≤
        ∑' i : FirstTreeInputTupleIndex (RGTorusPattern T),
          (∑ j : Fin (i.1 + 1), g U i j) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm, coord_markedConnectedKernel]
    refine (mul_le_mul_of_nonneg_right enorm_tsum_le_tsum_enorm bot_le).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [markedTupleWeight_mul_coord, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _),
      norm_div, Complex.norm_natCast]
    have hfac : (0 : ℝ) < ((i.1 + 1).factorial : ℝ) := by positivity
    calc ENNReal.ofReal (‖∑ j : Fin (i.1 + 1), (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v =>
            (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) • wI (i.2 v)))‖ /
            ((i.1 + 1).factorial : ℝ) * ℓ U)
        ≤ ENNReal.ofReal ((∑ j : Fin (i.1 + 1), ‖(monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v =>
            (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) • wI (i.2 v)))‖ *
              ℓ U) * ((i.1 + 1).factorial : ℝ)⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_eq_mul_inv, mul_right_comm, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
            (Real.exp_pos _).le) (by positivity)
      _ = _ := by
          rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast]
  refine (Finset.sum_le_sum fun U _ => hU U).trans ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  -- the per-tuple bound for each slot
  have htup (i : FirstTreeInputTupleIndex (RGTorusPattern T)) (j : Fin (i.1 + 1)) :
      (∑ U : Finset (Fin (2 * d)), g U i j) ≤
        if x ∈ rgTorusPatternSupport (i.2 j) then
          firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
            (markedSlotActivity o μ i.2 j) k id else 0 := by
    split_ifs with hx
    · have h := witnessMovingSelectedTuple_le_of_bareSymbol F z₀ hw sp hy0 hy1 hy2 s ε c hs hε hc.le out W B hrep i.2 {j}
        {x} (fun z hz => ⟨j, (Finset.mem_singleton.mp hz) ▸ hx⟩)
      have hact : (fun v => if v ∈ ({j} : Finset (Fin (i.1 + 1))) then
          sp.movingMarkPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (i.2 v) else sp.movingOrdPlace s ε c (fun b => ‖W b‖) (fun f => ‖B f‖) (i.2 v)) =
          markedSlotActivity o μ i.2 j := by
        funext v
        simp only [markedSlotActivity, Finset.mem_singleton, o, μ]
      rw [hact] at h
      refine le_of_eq_of_le (Finset.sum_congr rfl fun U _ => ?_) h
      simp only [g, ℓ, Finset.insert_eq]
      convert rfl
    · have hb : bM (i.2 j) = 0 := by
        rw [hbM, ← sp.mk_eq, (sp.mk_root _ hx).1, (sp.mk_root _ hx).2, add_zero]
      have hzero : gaussianCovarianceJointCumulant C
          (fun v => (if v ∈ ({j} : Finset (Fin (i.1 + 1))) then bM (i.2 v) else α (i.2 v)) •
            wI (i.2 v)) = 0 := by
        rw [firstTreeCovarianceCumulant_smul_inputs, Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [if_pos (Finset.mem_singleton_self j), hb]), zero_smul]
      exact le_of_eq (Finset.sum_eq_zero fun U _ => by simp only [g, hzero, map_zero, norm_zero,
        zero_mul, ENNReal.ofReal_zero])
  calc (∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), ∑ U : Finset (Fin (2 * d)),
        (∑ j : Fin (i.1 + 1), g U i j) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹)
      ≤ ∑' i : FirstTreeInputTupleIndex (RGTorusPattern T), (∑ j : Fin (i.1 + 1),
          if x ∈ rgTorusPatternSupport (i.2 j) then
            firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (i.2 v))
              (markedSlotActivity o μ i.2 j) k id else 0) * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← Finset.sum_mul, Finset.sum_comm]
        exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => htup i j) bot_le
    _ = ∑' r : ℕ, (∑' p : Fin (r + 1) → RGTorusPattern T, ∑ j : Fin (r + 1),
          if x ∈ rgTorusPatternSupport (p j) then
            firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (p v))
              (markedSlotActivity o μ p j) k id else 0) / ((r + 1).factorial : ℝ≥0∞) := by
        rw [ENNReal.tsum_sigma']
        refine tsum_congr fun r => ?_
        dsimp only
        rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ lam⁻¹ * Φ := by
        convert markedSlotSeries_le (fun P : RGTorusPattern T => rgTorusPatternSupport P) o μ
          k hk x u hu G δo δm hrow (fun z => by convert ho z) hm lam hlam0 hlam

end

end TiltedIsing.Impl.Transfer
end
