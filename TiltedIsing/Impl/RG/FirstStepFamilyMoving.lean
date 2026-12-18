-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyFixed
public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.MovingCutoffFirstStepEnvelope
import Mathlib.Tactic

/-! # The moving source family belongs to the multiplier Gram class

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The whole-torus identity is used, including at the
bare zeros. The mass and every vector-bound constant precede the member.
-/

@[expose] public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The two radial summands lie in `[0,1]`; their sum lies in `[0,2]`,
which already suffices for the distinguished interior norm bound.
No disjointness assumption is needed for this particular bound. -/
theorem firstStepFamilyMoving_interiorBound (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    ‖1 - (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)‖ ≤ 1 := by
  have hh (q : ℝ × ℝ) : 0 ≤ physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ∧
      physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ≤ 1 :=
    dressedDispersionSourceData_cutoff_bounds F.source _
  have hp := hh (physicalTorusChartDifference k
    ((physicalDispersionPoint (sourceFastSetup F y) 0).re,
      (physicalDispersionPoint (sourceFastSetup F y) 0).im))
  have hm := hh (physicalTorusChartDifference k
    ((physicalDispersionPoint (sourceFastSetup F y) 1).re,
      (physicalDispersionPoint (sourceFastSetup F y) 1).im))
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply abs_le.mpr
  unfold physicalDispersionCutoff
  constructor <;> linarith

/-- A supremum budget on the normalized momentum square provides an
ordinary Gram mass for the same moving multiplier and cutoff
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem firstStepFamilyMoving_covariance_of_supBound (F : DressedDispersionSourceFastFamily)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y k, k ∈ physicalMomentumFundamentalSquare →
      ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ B) :
    ∃ D : FirstStepFamilyCovariance
        (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) ⟨B + 1, by positivity⟩,
      D.symbol = (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) ∧
      D.multiplier = (fun y => movingFastCovarianceSymbol (sourceFastSetup F y)) ∧
      D.cutoff = (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)) := by
  have hmeas (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
      AEStronglyMeasurable (movingFastCovarianceSymbol (sourceFastSetup F y))
        fatPatternMomentumMeasure :=
    (F.movingFastCovariance_jointContinuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hnorm (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
      ∀ᵐ k ∂fatPatternMomentumMeasure,
        ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ B := by
    filter_upwards [firstStepFamily_ae_momentumSquare] with k hk
    exact hbound y k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  have hi (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
      Integrable (movingFastCovarianceSymbol (sourceFastSetup F y)) fatPatternMomentumMeasure :=
    (integrable_const B).mono' (hmeas y) (hnorm y)
  refine ⟨{
    symbol := fun k => F.source.chart.D.μ (physicalPlaneToComplex k)
    multiplier := fun y => movingFastCovarianceSymbol (sourceFastSetup F y)
    cutoff := fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)
    multiplier_integrable := hi
    multiplier_mass := ?_
    identity := ?_
    interior_measurable := ?_
    interior_bound := ?_ }, rfl, rfl, rfl⟩
  · intro y
    change _ ≤ B+1
    have hh := integral_mono_ae (hi y).norm (integrable_const B) (hnorm y)
    have hvol : fatPatternMomentumMeasure.real Set.univ = 1 := by simp
    rw [integral_const, hvol, one_smul] at hh
    linarith
  · intro y
    filter_upwards [] with k
    exact movingFirstIntegration_fastCovariance_fullMultiplierIdentity F y k
  · intro y
    have hh : Continuous fun k : ℝ × ℝ => physicalDispersionCutoff (sourceFastSetup F y) k :=
      by
        have hcomp := F.toSmall.physicalCutoff_jointContinuous.comp
          (show Continuous (fun k : ℝ × ℝ => (y,k)) from
            continuous_const.prodMk continuous_id)
        simpa only [sourceFastSetup, Function.comp_def] using hcomp
    exact (continuous_const.sub (Complex.continuous_ofReal.comp hh)).aestronglyMeasurable
  · intro y
    exact Filter.Eventually.of_forall (firstStepFamilyMoving_interiorBound F y)

/-- The actual moving covariance has a multiplier class with one Gram
constant over its full moving parameter ball. -/
theorem firstStepFamilyMoving_covariance (F : DressedDispersionSourceFastFamily) :
    ∃ C : FirstStepFamilyGramConstants,
      ∃ D : FirstStepFamilyCovariance
        (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C,
      D.symbol = (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) ∧
      D.multiplier = (fun y => movingFastCovarianceSymbol (sourceFastSetup F y)) ∧
      D.cutoff = (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)) := by
  obtain ⟨B, hB, hbound⟩ := F.movingFastCovariance_uniformBound
  obtain ⟨D, hsymbol, hmult, hcut⟩ := firstStepFamilyMoving_covariance_of_supBound F hB hbound
  exact ⟨⟨B + 1, by positivity⟩, D, hsymbol, hmult, hcut⟩

/-- Identification with the actual moving spatial coefficient; no surrogate kernel is used. -/
theorem firstStepFamilyMoving_normalizedInverse
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (x : ℤ × ℤ) :
    dressedSourceFastSpatialMatrixElement F y x =
      normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F y)) x := by
  classical
  let f := movingFastCovarianceSymbol (sourceFastSetup F y)
  have hintegrand : dressedSourceFastCoefficientIntegrand F y x = fun k =>
      if k ∈ momentumSquare then f k * Complex.exp
        (Complex.I * ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ)) else 0 := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · have hk' : k ∈ physicalMomentumFundamentalSquare := by
        simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk
      simp only [dressedSourceFastCoefficientIntegrand, Set.indicator_of_mem hk',
        physicalMomentumCharacter, if_pos hk, f]
      rw [show Complex.exp (Complex.I * ↑(k.1 * ↑x.1 + k.2 * ↑x.2)) =
        Complex.exp (Complex.I * ↑k.1 * ↑x.1 + Complex.I * ↑k.2 * ↑x.2) by
          congr 1
          push_cast
          ring]
      exact mul_comm _ _
    · have hk' : k ∉ physicalMomentumFundamentalSquare := by
        intro h
        apply hk
        simpa [physicalMomentumFundamentalSquare, momentumSquare] using h
      simp [dressedSourceFastCoefficientIntegrand, hk, hk']
  unfold dressedSourceFastSpatialMatrixElement normalizedFourierInverse
  rw [hintegrand]
  simp only [Complex.real_smul]
  rw [Measure.volume_eq_prod ℝ ℝ]
  simp [f]

/-- A complete original-model class for the moving source must supply this
bare-symbol identification. The general source carrier does not store it.
This lemma records the exact boundary without inserting it as a source-node
hypothesis. -/
theorem firstStepFamilyMoving_bareSymbol_required
    (F : DressedDispersionSourceFastFamily) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (h : K.covariance.symbol = fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) :
    (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) = kasteleynSymbol K.weights :=
  h.symm.trans K.symbol_eq

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamilyMoving_covariance`

Verbatim Lean statement:

```lean
theorem firstStepFamilyMoving_covariance (F : DressedDispersionSourceFastFamily) :
    ∃ C : FirstStepFamilyGramConstants,
      ∃ D : FirstStepFamilyCovariance
        (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C,
      D.symbol = (fun k => F.source.chart.D.μ (physicalPlaneToComplex k)) ∧
      D.multiplier = (fun y => movingFastCovarianceSymbol (sourceFastSetup F y)) ∧
      D.cutoff = (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ))
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
