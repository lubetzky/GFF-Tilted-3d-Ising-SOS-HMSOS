-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceMarkedMass
public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusSplit
import Mathlib.Tactic

/-! # Absolute convergence of the signed ultraviolet source series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge MeasureTheory
open scoped Classical ENNReal InnerProductSpace FirstSourceGaussianBanach

private theorem sourcePatternMultiplier_norm_le {T : RGTorusShape} (P : RGTorusPattern T)
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ) :
    ‖rgTorusPatternSourceMultiplier P A‖ ≤
      Real.exp (ρ * (rgTorusPatternSupport P).card) := by
  unfold rgTorusPatternSourceMultiplier
  rw [norm_prod, rgTorusPatternSupport_card]
  simp only [Complex.norm_exp]
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ _e ∈ P.val, ρ := Finset.sum_le_sum fun e _ => (Complex.re_le_norm _).trans (hA e)
    _ = (rgTorusPatternSize P : ℝ) * ρ := by simp [rgTorusPatternSize, nsmul_eq_mul]
    _ ≤ _ := by push_cast; nlinarith [mul_nonneg hρ (Nat.cast_nonneg (α := ℝ) (rgTorusPatternSize P))]

private theorem movingChartActivity_mul_source {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P)
    (z a : ℂ) (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ) :
    witnessMovingChartActivity cut y 0 c ch (z * a) W B =
      ‖a‖ * witnessMovingChartActivity cut y 0 c ch z W B := by
  simp only [witnessMovingChartActivity, witnessMovingChartEnvelope, norm_div, norm_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The signed ultraviolet logarithm at finite source is absolutely summable
on the same moving covariance when its thin and fat chart rates have a source
reserve and the sum with the free-edge rate is below the tree threshold.
The scalar coordinate is included (Theorem 5.15 [`thm:torus-first-step`]; eq. (5.40) [`eq:finite-source-shell-difference`]). -/
theorem LastModeMovingCoordinates.sourceLog_summable_of_chartRates
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (c u ρ : ℝ) (hc : 0 ≤ c) (hu : 0 < u) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (W : HexCoord → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (B : CorrectGramBlackForm → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (hrep : ∀ f b, witnessMovingCorrectedCovariance T y cut.cutoff.weights
      (sourceFastSetup S.family S.member) f b = ⟪W b, B f⟫_ℂ)
    (G δ K : ℝ≥0∞) (hδ : δ ≠ ⊤) (hK : K ≠ ⊤) :
    let Γ := rgPeriodLattice T.basis
    let k x z := 2 * torusFirstTreesStencilEdge Γ 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
    let place {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ) :=
      ENNReal.ofReal (witnessMovingChartActivity cut y 0 c ch z (‖W ·‖) (‖B ·‖))
    let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
    let unmarked P := place (fatChart P) (torusFirstStepImageSplitScalar Q hT cut y true P) +
      place (ordinary P) (torusFirstStepImageSplitScalar Q hT cut y false P)
    (∀ x, (∑' z, k x z) ≤ G) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then unmarked P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (u + ρ)) (rgTorusPatternSupport P)
      else 0) ≤ δ) →
    (∀ e : F, ∀ z : ℂ, place (ordinary (torusFirstTreesFreeSourcePattern e.val)) z ≤
      K * ENNReal.ofReal ‖z‖) →
    4 * (G * (δ + 3 * (K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u)))) /
      ENNReal.ofReal u) < 1 →
    let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out F A
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let log := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (externalCovarianceFunctional C) V)
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
    ∃ activity : TorusFirstTreesInput T F → ℝ≥0∞,
      let E := K * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * u))
      (∀ x, firstTreePatternSeries (torusFirstTreesInputSupport (F := F)) activity k x ≤
        (δ + 3 * E) / (1 - 4 * (G * (δ + 3 * E) / ENNReal.ofReal u))) ∧
      ∀ r (p : Fin (r + 1) → TorusFirstTreesInput T F),
        let base t := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern t) *
          torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y t
        (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
          ‖(monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out p base A)‖) ≤
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p := by
  intro Γ k place ordinary unmarked hrow hroot hfree hsmall V C log
  let w := cut.cutoff.weights
  let P := torusFirstTreesInputPattern (T := T) (F := F)
  let support := torusFirstTreesInputSupport (T := T) (F := F)
  let X (p : TorusFirstTreesInput T F) :=
    torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.val)
      (c * Real.sqrt cut.cutoff.d.val) out (P p)
      (torusFirstTreesPatchInputSign (P p) *
        (torusFirstTreesInputBaseScalar D β ξ hT w y p * torusFirstTreesInputSourceFactor A p))
  let interaction P := unmarked P * ENNReal.ofReal (Real.exp (ρ * (rgTorusPatternSupport P).card))
  let activity := torusFirstTreesCombinedActivity (F := F) w y A interaction K
  let ch (b : Bool) (p : TorusFirstTreesInput T F) : TorusFirstTreesInputChart (P p) :=
    match p with
    | .inl Q => if b then fatChart Q else ordinary Q
    | .inr e => ordinary (torusFirstTreesFreeSourcePattern e.val)
  let coef (b : Bool) (p : TorusFirstTreesInput T F) : ℂ :=
    match p with
    | .inl Q' => torusFirstStepImageSplitScalar Q hT cut y b Q' * torusFirstTreesInputSourceFactor A p
    | .inr _ => if b then 0 else torusFirstTreesPatchInputSign (P p) *
        (torusFirstTreesInputBaseScalar D β ξ hT w y p * torusFirstTreesInputSourceFactor A p)
  have ho (P : RGTorusPattern T) : ((ordinary P).patchMatrix w y).det ≠ 0 := by
    simp [ordinary, TorusFirstTreesInputChart.ordinary_patchMatrix]
  have hchart (b : Bool) (p : TorusFirstTreesInput T F) : ((ch b p).patchMatrix w y).det ≠ 0 := by
    cases p with
    | inl Q => cases b <;> first | exact ho Q | exact hdet Q
    | inr e => exact ho _
  have hcoef (p : TorusFirstTreesInput T F) : coef true p + coef false p =
      torusFirstTreesPatchInputSign (P p) *
        (torusFirstTreesInputBaseScalar D β ξ hT w y p * torusFirstTreesInputSourceFactor A p) := by
    cases p with
    | inl Q' =>
      change _ * _ + _ * _ = _
      rw [← add_mul, ← mul_assoc]
      have h := torusFirstStep_imageSplitScalar_add Q hT cut y (.inl Q')
      simp only [torusFirstTreesInputPattern, torusFirstTreesInputSourceFactor,
        rgTorusPatternSourceMultiplier, Pi.zero_apply, Complex.exp_zero,
        Finset.prod_const_one, mul_one] at h
      rw [h]
      rfl
    | inr e => simp [coef]
  have hplace (p : TorusFirstTreesInput T F) :
      place (ch true p) (coef true p) + place (ch false p) (coef false p) ≤ activity p := by
    cases p with
    | inl Q' =>
      have hmul (b : Bool) :
          place (ch b (.inl Q')) (coef b (.inl Q')) =
            place (ch b (.inl Q')) (torusFirstStepImageSplitScalar Q hT cut y b Q') *
              ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q' A‖ := by
        dsimp only [coef, place, torusFirstTreesInputSourceFactor]
        rw [movingChartActivity_mul_source, ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
      rw [hmul true, hmul false, ← add_mul]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (sourcePatternMultiplier_norm_le Q' A ρ hρ hA)) bot_le
    | inr e =>
      change place (ordinary (torusFirstTreesFreeSourcePattern e.val)) 0 +
        place (ordinary (torusFirstTreesFreeSourcePattern e.val)) _ ≤ activity (.inr e)
      have hzero : place (ordinary (torusFirstTreesFreeSourcePattern e.val)) 0 = 0 := by
        simp [place, witnessMovingChartActivity, witnessMovingChartEnvelope]
      rw [hzero, zero_add]
      refine (hfree e _).trans_eq ?_
      simp [coef, activity, torusFirstTreesCombinedActivity, torusFirstTreesInputBaseScalar,
        torusFirstTreesInputSourceFactor, torusFirstTreesPatchInputSign]
  have htuple (r : ℕ) (p : Fin (r + 1) → TorusFirstTreesInput T F) :
      (∑ Z : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord Z (gaussianCovarianceJointCumulant C (X ∘ p))‖) ≤
        firstTreePatternTupleWeight support activity k p := by
    have h := witnessMovingSiteTuple_split_le_of_bareSymbol T cut S.family S.member hbare
      (P ∘ p) (fun b j => ch b (p j)) (fun b j => coef b (p j)) y hy.1 hy.2.1 hy.2.2
      0 0 c le_rfl le_rfl hc out ∅ (by simp) (fun b j _ => hchart b (p j)) W B hrep
    dsimp only at h
    simp only [zero_mul, Real.exp_zero, mul_one, hcoef] at h
    refine h.trans ?_
    unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    apply Finset.sum_le_sum
    intro tree _
    simp only [id_eq, Function.comp_apply, P, torusFirstTrees_inputPattern_support,
      mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun j _ => hplace (p j))) bot_le
  have hi (x : QuotientHexVertex Γ) :
      (∑' P, if x ∈ rgTorusPatternSupport P then interaction P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)
        else 0) ≤ δ := by
    refine le_trans (le_of_eq (tsum_congr fun P => ?_)) (hroot x)
    by_cases hx : x ∈ rgTorusPatternSupport P
    · simp only [hx, ite_true, interaction, mul_assoc]
      rw [firstTreeExpWeight_ofReal u hu.le, firstTreeExpWeight_ofReal (u + ρ) (by positivity),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      rw [show ρ * (rgTorusPatternSupport P).card + u * (rgTorusPatternSupport P).card =
        (u + ρ) * (rgTorusPatternSupport P).card by ring]
    · simp [hx]
  have hy' (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · change ‖y 0‖ = 1
      rw [hy.1, norm_one]
    · exact hy.2.1
    · exact hy.2.2
  have hwnd := torusFirstTrees_combinedWindowSeries_le_of_interactionRooted F w y hy' A ρ hρ hρ₁
    (fun e _ => hA e) interaction k u hu G δ K hrow hi
  have hwindow : firstTreeWindowPatternSeries support activity k ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top (by
      apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.mul_ne_top (by simp) hδ
      · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)))
      (ne_of_gt (tsub_pos_iff_lt.mpr hsmall))) hwnd
  refine ⟨?_, activity, torusFirstTrees_combinedRootedSeries_le_of_interactionRooted F w y hy'
    A ρ hρ hρ₁ (fun e _ => hA e) interaction k u hu G δ K hrow hi, ?_⟩
  swap
  · intro r p
    simpa only [lastModeSampledSourceTuple, X, C, P, w, support, Function.comp_def, mul_assoc] using htuple r p
  intro U
  let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C (X ∘ i.2)) /
      ((i.1 + 1).factorial : ℂ)
  have hmass : (∑' i, ENNReal.ofReal ‖term i‖) ≤ firstTreeWindowPatternSeries support activity k := by
    calc
      _ ≤ ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
          firstTreePatternTupleWeight support activity k i.2 * ((i.1 + 1).factorial : ℝ≥0∞)⁻¹ := by
        apply ENNReal.tsum_le_tsum
        intro i
        dsimp only [term]
        rw [norm_div, Complex.norm_natCast,
          ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (i.1 + 1).factorial),
          ENNReal.ofReal_natCast, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun Z => ENNReal.ofReal
          ‖(monomialBasis d).coord Z (gaussianCovarianceJointCumulant C (X ∘ i.2))‖)
          (fun _ _ => bot_le) (Finset.mem_univ U)).trans (htuple i.1 i.2)) bot_le
      _ ≤ _ := by
        rw [ENNReal.tsum_sigma']
        apply ENNReal.tsum_le_tsum
        intro r
        change (∑' p : Fin (r + 1) → TorusFirstTreesInput T F,
          firstTreePatternTupleWeight support activity k p * ((r + 1).factorial : ℝ≥0∞)⁻¹) ≤ _
        rw [ENNReal.tsum_mul_right, div_eq_mul_inv]
        apply mul_le_mul'
        · unfold firstTreePatternTupleWeight
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          simp only [tsum_fintype]
          exact le_rfl
        · exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.factorial_le (Nat.le_succ r))
  have hsum := (torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (term i)) hwindow hmass).1
  have horder (r : ℕ) : (monomialBasis d).coord U (log (r + 1)) =
      ∑ p : Fin (r + 1) → TorusFirstTreesInput T F, term ⟨r, p⟩ := by
    have h := congrArg ((monomialBasis d).coord U)
      (firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) C X)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ p : Fin (r + 1) → TorusFirstTreesInput T F, _) =
      (monomialBasis d).coord U (log (r + 1)) at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro p _
    simp only [term, div_eq_mul_inv, mul_comm]
    rfl
  apply (summable_nat_add_iff 1).mp
  simpa only [horder] using firstSource_finite_order_norm_summable _ hsum

end TiltedIsing.Impl.Transfer
