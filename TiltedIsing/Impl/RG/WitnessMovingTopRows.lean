-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingTopLemmas
import Mathlib.Tactic

/-! # The first step with the scaled row exponent installed, and its row bounds

The selected first step `S` of the top assembly is replaced by `S'` of the same `s, b`, scale and
external exponent whose row exponent is `eta * sqrt s` (`HmsosSampledNormalizationFirstStep.withFastEnvelope`,
as in `hmsosSampledNormalization_firstStep_withScaledFastRows`); the fast-row hypotheses of the seed and
of the scaled witness hold for `S'` at that exponent with the SAME `eta`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

theorem packet6_scaledFirstStep
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (support : ℝ) (hSupport : 0 < support) :
    ∃ η > 0, ∀ {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
      S.constants.scale ≤ support * S.s.val →
      ∃ S' : HmsosSampledNormalizationFirstStep W cap extExponent extBound,
        S'.s = S.s ∧ S'.b = S.b ∧ S'.sites = S.sites ∧ S'.constants.scale = S.constants.scale ∧
        S'.constants.externalExponent = S.constants.externalExponent ∧
        S'.constants.rowExponent = η * Real.sqrt S.s.val ∧
        ∃ Cfast Mrow : ℝ, 0 < Cfast ∧ 0 < Mrow ∧
          (∀ w z, ∀ k ∈ momentumSquare,
            ‖movingFastCovarianceSymbol (sourceFastSetup (S'.exactZero w).toFast z) k‖ ≤ Cfast) ∧
          (∀ w z, Summable (fun x => firstIntegrationSpatialWeight (η * Real.sqrt S.s.val) x *
              ‖dressedSourceFastSpatialMatrixElement (S'.exactZero w).toFast z x‖) ∧
            firstStepPlanarWeightedNorm (η * Real.sqrt S.s.val)
              (dressedSourceFastSpatialMatrixElement (S'.exactZero w).toFast z) ≤ Mrow) := by
  obtain ⟨η, hη, henv⟩ := hmsosSampledNormalization_fastEnvelope_uniform_scaled W hW support hSupport
  refine ⟨η, hη, fun {cap extExponent extBound} S hscale => ?_⟩
  obtain ⟨Cfast, M, row, hCfast, hM, hrow0, hsum, hmass, h⟩ := henv S hscale
  refine ⟨S.withFastEnvelope (mul_pos hη (Real.sqrt_pos.2 S.s.property)) hM row hrow0 hsum hmass
    (fun w z => (h w z).2.1) (fun w z => (h w z).2.2), rfl, rfl, rfl, rfl, rfl, rfl, Cfast, M,
    hCfast, hM, fun w z k _ => (h w z).1 k, fun w z => ?_⟩
  set a := η * Real.sqrt S.s.val with ha
  have ha0 : 0 ≤ a := by positivity
  have hle (x : ℤ × ℤ) : firstIntegrationSpatialWeight a x * ‖dressedSourceFastSpatialMatrixElement
      (S.exactZero w).toFast z x‖ ≤ firstIntegrationTreeSpatialWeight a x * row x := by
    have h1 : firstIntegrationSpatialWeight a x ≤ firstIntegrationTreeSpatialWeight a x := by
      unfold firstIntegrationSpatialWeight firstIntegrationTreeSpatialWeight
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ha0)
      linarith
    have h2 : ‖dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z x‖ ≤ row x := by
      calc ‖dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z x‖
          = ‖(S.family w).covariance.kernel z x‖ := by rw [S.covariance_eq w z x]
        _ ≤ row x := (h w z).2.1 x
    exact mul_le_mul h1 h2 (norm_nonneg _) (by unfold firstIntegrationTreeSpatialWeight; positivity)
  have hs : Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight a x *
      ‖dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z x‖) :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg (by unfold firstIntegrationSpatialWeight; positivity)
      (norm_nonneg _)) hle
  refine ⟨hs, ?_⟩
  unfold firstStepPlanarWeightedNorm
  exact (hs.tsum_le_tsum hle hsum).trans hmass

end

end TiltedIsing.Impl.RG.Weak51

