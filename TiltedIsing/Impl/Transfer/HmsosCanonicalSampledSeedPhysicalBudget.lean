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

/-! # Physical chart majorant for the signed ultraviolet tuples -/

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
/-- The physical paired site tuple is paid by the completed chart activity,
including the improved interior black leg. The estimate uses the single
representative activity `c` in both colours (Theorem 5.15 [`thm:torus-first-step`]). -/
theorem LastModeMovingCoordinates.sourceTuple_mass_le_of_chartRates
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ) (cut : TorusFirstStepCutoff)
    {y : Fin 3 → ℂ} (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((fatChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (F : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (W : HexCoord → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (B : CorrectGramBlackForm → WithLp 2 (Lp ℂ 2 (witnessMovingGridMeasure T y) ×
      Lp ℂ 2 (witnessMovingGridMeasure T y)))
    (hrep : ∀ f b, witnessMovingCorrectedCovariance T y cut.cutoff.weights
      (sourceFastSetup S.family S.member) f b = ⟪W b, B f⟫_ℂ)
    (K : ℝ≥0∞) :
    let Γ := rgPeriodLattice T.basis
    let k x z := 2 * torusFirstTreesStencilEdge Γ 0
      (witnessMovingFastQuotient S.family S.member y ∘ torusFirstStepModeQuotientEquiv T) x z
    let place {P : RGTorusPattern T} (ch : TorusFirstTreesInputChart P) (z : ℂ) :=
      ENNReal.ofReal (witnessMovingChartActivity cut y 0 c ch z (‖W ·‖) (‖B ·‖))
    let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
    let unmarked P := place (fatChart P) (torusFirstStepImageSplitScalar Q hT cut y true P) +
      place (ordinary P) (torusFirstStepImageSplitScalar Q hT cut y false P)
    (∀ e : F, ∀ z : ℂ, place (ordinary (torusFirstTreesFreeSourcePattern e.val)) z ≤
      K * ENNReal.ofReal ‖z‖) →
    let interaction P := unmarked P * ENNReal.ofReal (Real.exp (ρ * (rgTorusPatternSupport P).card))
    let activity := torusFirstTreesCombinedActivity (F := F) cut.cutoff.weights y A interaction K
    ∀ r (p : Fin (r + 1) → TorusFirstTreesInput T F),
      let base t := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern t) *
        torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y t
      (∑ U : Finset (Fin (2 * d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (lastModeSampledSourceTuple S cut c out p base A)‖) ≤
        firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p := by
  intro Γ k place ordinary unmarked hfree interaction activity
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let w := cut.cutoff.weights
  let P := torusFirstTreesInputPattern (T := T) (F := F)
  let support := torusFirstTreesInputSupport (T := T) (F := F)
  let X (p : TorusFirstTreesInput T F) :=
    torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.val)
      (c * Real.sqrt cut.cutoff.d.val) out (P p)
      (torusFirstTreesPatchInputSign (P p) *
        (torusFirstTreesInputBaseScalar D β ξ hT w y p * torusFirstTreesInputSourceFactor A p))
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
      simp [coef, activity, w, torusFirstTreesCombinedActivity, torusFirstTreesInputBaseScalar,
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
  intro r p
  simpa only [lastModeSampledSourceTuple, X, C, P, w, support, Function.comp_def, mul_assoc] using htuple r p

end TiltedIsing.Impl.Transfer
