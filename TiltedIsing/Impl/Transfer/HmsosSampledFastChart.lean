-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledChartContinuity
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointFast
import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynRows
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
import all TiltedIsing.Impl.RG.DressedDispersionFamilyFastRegularity
import Mathlib.Tactic

/-! # Uniform fast Fourier rows of the selected zero-tuning chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The uniform fast multiplier bound survives choice of a different
witness for the same bare chart, scale and quadratic parameter. This
selects the cutoff ceiling before the framed step, and the bound before
its weight and parameter (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem hmsosI103SampledFastMultiplier_bound_of_compactWeights
    (Liq : CoefficientRgCompactLiquidWeightSet) :
    ∃ capScale > (0 : ℝ), ∀ {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
      (∀ w : W, w.val.toLiquidHoneycombWeights ∈ Liq.weights) →
      S.s.val ≤ capScale → S.b.val ≤ capScale →
      ∃ B : ℝ, 0 < B ∧ ∀ (w : W)
        (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar),
        ∀ k ∈ physicalMomentumFundamentalSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup (S.exactZero w).toFast y) k‖ ≤ B := by
  obtain ⟨u, _, hu, _, prepare⟩ := coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff Liq
  refine ⟨u, hu, ?_⟩
  intro W cap extExponent extBound S hLiq hs hb
  obtain ⟨B, _, _, _, hB, _, _, _, _, _, bounds⟩ := prepare S.s hs S.b.val S.b.property hb
  refine ⟨B, hB, fun w y k hk => ?_⟩
  let v := w.val.toLiquidHoneycombWeights
  obtain ⟨Wt, hs', hb', _, _, _, _, hSymbol, _⟩ := bounds v (hLiq w)
  let G := kasteleynMovingFastFamilyOf v Wt S.s S.b.val S.b.property hs' hb'
  let z : DressedSourceParameter S.s.val S.b.val :=
    ⟨y.val, by simpa only [S.s_eq w, S.b_eq w] using y.property⟩
  have he := sourceFastSetup_eq_of_chart_eq (A := (S.exactZero w).toFast) (B := G)
    (y := y) (z := z) (S.chart_eq w) (S.s_eq w) rfl
  rw [he]
  exact hSymbol z k hk

set_option backward.isDefEq.respectTransparency false in
/-- On the selected chart the actual fast Fourier rows vary continuously
along the prescribed-center weight map. The same support margin used
for the slow dispersion keeps the cutoff away from the chart boundary
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.fastRows_continuous_of_bareMargin_and_multiplierBound
    {Q : Set OpenDensitySimplex}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m B : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (hScaleπ : S.constants.scale < Real.pi)
    (hBound : ∀ (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar),
      ∀ k ∈ physicalMomentumFundamentalSquare,
        ‖movingFastCovarianceSymbol (sourceFastSetup (S.exactZero w).toFast y) k‖ ≤ B)
    (x : ℤ × ℤ) :
    Continuous fun v => dressedSourceFastSpatialMatrixElement
      (S.exactZero (A.weight v)).toFast (A.parameter v) x := by
  let X := Q × DressedSourceParameter S.s.val S.b.val
  let : FirstCountableTopology OpenDensitySimplex := by unfold OpenDensitySimplex; infer_instance
  let : FirstCountableTopology X := by dsimp [X]; infer_instance
  let w (v : X) := (A.weight v).val.toLiquidHoneycombWeights
  let F (v : X) := (S.exactZero (A.weight v)).toFast
  let P (v : X) := sourceFastSetup (F v) (A.parameter v)
  let y (v : X) := v.2.val
  let p (v : X) := physicalPlaneToComplex (coefficientRgOrientedFermiMomentum v.1.val)
  have hCenter := A.prescribedPlus_of_bareMargin hMargin hSmall
  have hCenterCoordinates (v : X) : (A.cutoff v).shell.p 0 = coefficientRgOrientedFermiMomentum v.1.val := by
    rw [congrFun (A.physical_chart v).2.1 0]
    change physicalDispersionPointCoordinates (P v) 0 = _
    have hFixed : physicalDispersionPlusPoint (P v) = p v := hCenter v
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint, hFixed, p, physicalPlaneToComplex]
  have hp : Continuous p := by
    obtain ⟨hPoints, _, _, _, _⟩ := A.geometry_continuous_of_prescribedPlus hCenter
    have h := (hPoints 0).congr hCenterCoordinates
    exact (Complex.continuous_ofReal.comp h.fst).add ((Complex.continuous_ofReal.comp h.snd).mul_const Complex.I)
  have hμ (v : X) (k : ℝ × ℝ) : (P v).mu k = kasteleynSymbol (w v) k := by
    change (S.exactZero (A.weight v)).source.chart.D.μ (physicalPlaneToComplex k) = _
    rw [S.chart_eq (A.weight v)]
    exact kasteleynBareDispersion_plane _ _
  have hχ (v : X) : (P v).chi = honeycombShellCutoff := by
    change (S.exactZero (A.weight v)).source.chart.chi = _
    rw [S.chart_eq (A.weight v)]
    rfl
  have hLinear (v : X) : physicalDispersionLinearCoefficient (P v) =
      bareGradientCoordinates (kasteleynBareDispersion (w v)) (p v) - (y v).2 := by
    change bareGradientCoordinates (P v).D (physicalDispersionPlusPoint (P v)) - (P v).y.2 = _
    have hD : (P v).D = kasteleynBareDispersion (w v) := by
      change (S.exactZero (A.weight v)).source.chart.D = _
      rw [S.chart_eq (A.weight v)]
      rfl
    rw [hD, hCenter v, show (P v).y = y v from A.parameter_eq v]
  have hZero (v : X) (q : ℝ × ℝ) (hq : S.constants.scale < momentumNorm q) :
      physicalDispersionAdaptedCutoff (P v) q = 0 := by
    let C := dressedSourceChartControl (F v).source
    have hcap : dressedSourceFastScale (F v).source ≤ C.scaleBound :=
      (dressedSourceFastScale_spec (F v).source).2.1.trans
        ((dressedDispersionSourceSmallScale_spec (F v).source).2.1.trans
          (dressedSourceContinuityEpsilon_spec (F v).source).2.1)
    by_contra hn
    have heq := dressedDispersionSourceFamilySetup_cutoff_eq (F v).toSmall.toSourceFamily
      ((F v).toSmall.sourceParameter (A.parameter v)) q
    have hsupport := C.plusSupport (F v).s₀.val (F v).s₀.property ((F v).s₀_small.trans hcap)
      (F v).bStar (F v).bStar_pos ((F v).bStar_small.trans hcap)
      (A.parameter v).val (A.parameter v).property q (heq ▸ hn)
    have hMatrix : C.matrixBound ≤ firstStepFamilyMovingSupportConstant (F v).source :=
      le_add_of_nonneg_right (dressedSourcePointEstimate (F v).source).pointBound_pos.le
    exact hq.not_ge (hsupport.trans ((mul_le_mul_of_nonneg_right hMatrix (F v).s₀.property.le).trans
      (S.support_le (A.weight v))))
  refine (coefficientRgFixedZeroFastRows_continuous_of_chartBounds w P y p S.s A.weight_continuous
    (continuous_subtype_val.comp continuous_snd) hp hCenter hLinear (fun v => S.s_eq (A.weight v))
    hχ hμ S.constants.scale_pos.le hScaleπ hZero (fun v k hk => hBound (A.weight v) (A.parameter v) k hk)
    x).congr ?_
  intro v
  exact (dressedSourceFastSpatialMatrixElement_eq_normalizedInverse (F v) (A.parameter v) x).symm

end TiltedIsing.Impl.Transfer
