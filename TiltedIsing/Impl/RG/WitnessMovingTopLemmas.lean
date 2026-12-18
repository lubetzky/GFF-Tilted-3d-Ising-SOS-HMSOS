-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagSeedMax
public import TiltedIsing.Impl.RG.WitnessMovingScaledWitness
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSelectedRows
public import TiltedIsing.Impl.Transfer.LastModeF54SampledUltravioletSpatialReserve
import Mathlib.Tactic

/-! # Two numerical lemmas of the top assembly

(i) the scaled fast-row envelope of the selected first step gives the row hypotheses of the diagonal
seed and of `generalFamilyIndexedMovingWitness_scaled_of_externalInputs` at the exponent `η √s`;
(ii) the spatial budget of the seed holds for every `κ` below an explicit constant when the row and
exterior exponents and the scale of the first step are `η √s`, `extLower √s`, `support s`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

/-- The scaled row envelope of `hmsosSampledNormalization_fastEnvelope_uniform_scaled`, in the form
of the row hypotheses of the seed (`_hfast`, `_hrow`) and of the shared-exponent theorem: the
constant `η` precedes the first step; `Cfast, Mrow` follow it. -/
theorem packet6_fastRows_of_scaledEnvelope
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (support : ℝ) (hSupport : 0 < support) :
    ∃ η > 0, ∀ {cap extExponent extBound : ℝ}
      (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
      S.constants.scale ≤ support * S.s.val →
      ∃ Cfast Mrow : ℝ, 0 < Cfast ∧ 0 < Mrow ∧
        (∀ w z, ∀ k ∈ momentumSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup (S.exactZero w).toFast z) k‖ ≤ Cfast) ∧
        (∀ w z, Summable (fun x => firstIntegrationSpatialWeight (η * Real.sqrt S.s.val) x *
            ‖dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z x‖) ∧
          firstStepPlanarWeightedNorm (η * Real.sqrt S.s.val)
            (dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z) ≤ Mrow) := by
  obtain ⟨η, hη, henv⟩ := hmsosSampledNormalization_fastEnvelope_uniform_scaled W hW support hSupport
  refine ⟨η, hη, fun {cap extExponent extBound} S hscale => ?_⟩
  obtain ⟨Cfast, M, row, hCfast, hM, hrow0, hsum, hmass, h⟩ := henv S hscale
  refine ⟨Cfast, M, hCfast, hM, fun w z k _ => (h w z).1 k, fun w z => ?_⟩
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

/-- The spatial budget of the diagonal seed from the scaled first step: it holds at every
`κ ≤ min (min (η/16) (extLower/16)) (min (min (extRate √support / 4) (1/16)) (p/384))`. -/
theorem packet6_spatialBudget_of_scaledStep
    (Cf : FirstStepFamilyConstants) (p extRate η extLower support s κ : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hκ0 : 0 ≤ κ) (hsupport : 0 ≤ support)
    (hrowE : Cf.rowExponent = η * Real.sqrt s) (hextE : Cf.externalExponent = extLower * Real.sqrt s)
    (hscale : Cf.scale = support * s)
    (hκ : κ ≤ min (min (η / 16) (extLower / 16))
      (min (min (extRate * Real.sqrt support / 4) (1 / 16)) (p / 384))) :
    LastModeSampledSpatialBudget Cf p extRate (η * Real.sqrt s) s κ := by
  have hu : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hu1 : Real.sqrt s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs1
  have h1 : κ ≤ η / 16 := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : κ ≤ extLower / 16 := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : κ ≤ extRate * Real.sqrt support / 4 :=
    hκ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 : κ ≤ 1 / 16 :=
    hκ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h5 : κ ≤ p / 384 := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hs1, hκ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrowE]; nlinarith [mul_le_mul_of_nonneg_right h1 hu]
  · rw [hextE]; nlinarith [mul_le_mul_of_nonneg_right h2 hu]
  · nlinarith [mul_le_mul_of_nonneg_right h1 hu]
  · rw [hscale, Real.sqrt_mul hsupport]
    nlinarith [mul_le_mul_of_nonneg_right h3 hu]
  · linarith
  · linarith

end

end TiltedIsing.Impl.RG.Weak51

