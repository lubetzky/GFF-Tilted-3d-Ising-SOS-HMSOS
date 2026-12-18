-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyForms
import Mathlib.Tactic

/-! # Recovery of the fixed-cutoff Gram API

The numerical mass depends only on the liquid weights. All cutoffs with
those weights belong to one class, with no common-profile restriction.
See the proof of Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

@[expose] public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The weight-only mass used by the fixed-cutoff proof. -/
noncomputable def firstStepFamilyFixedConstants (w : LiquidHoneycombWeights) :
    FirstStepFamilyGramConstants :=
  ⟨1 + fatPatternGramConstant w, by linarith [fatPatternGramConstant_nonneg w]⟩

/-- Membership of the normalized momentum square holds almost everywhere. -/
theorem firstStepFamily_ae_momentumSquare :
    ∀ᵐ k ∂fatPatternMomentumMeasure, k ∈ momentumSquare := by
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)) _

/-- Every fixed-cutoff object with these weights is in the same multiplier
class. Its radius and profile are unrestricted within the carrier. -/
noncomputable def firstStepFamilyFixed (w : LiquidHoneycombWeights) :
    FirstStepFamilyCovariance {D : FirstIntegrationCutoff // D.weights = w}
      (firstStepFamilyFixedConstants w) where
  symbol := kasteleynSymbol w
  multiplier := fun D => firstIntegrationFastMultiplier D.1
  cutoff := fun D k => (D.1.chi k : ℂ)
  multiplier_integrable := fun D => correctGramFastMultiplier_integrable D.1
  multiplier_mass := fun D => by
    have h := correctGramFastMultiplier_integral_le D.1
    change _ ≤ 1 + fatPatternGramConstant w
    rw [D.2] at h
    linarith
  identity := fun D => by
    filter_upwards [firstStepFamily_ae_momentumSquare] with k hk
    have h := correctFastCovariance_symbol D.1 k hk
    simpa only [D.2, Complex.ofReal_sub, Complex.ofReal_one] using h
  interior_measurable := fun D => by
    have h := D.1.chi_smooth.continuous
    exact (continuous_const.sub (Complex.continuous_ofReal.comp h)).aestronglyMeasurable
  interior_bound := fun D => by
    filter_upwards [] with k
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (D.1.chi_range k).2)]
    linarith [(D.1.chi_range k).1]

/-- The generalized covariance agrees with every form. -/
theorem firstStepFamilyFixed_covariance (D : FirstIntegrationCutoff)
    (form : CorrectGramBlackForm) (y : ℤ × ℤ) :
    firstStepFamilyCovariance (firstStepFamilyFixed D.weights) D.weights ⟨D,rfl⟩ form y =
      correctGramCovariance D form y := by
  cases form <;> rfl

/-- Recovery of the Gram statement, with exactly the same explicit
constant and decoration clauses. The declaration is unchanged. -/
theorem firstStepFamilyFixed_recovers (D : FirstIntegrationCutoff)
    (u : ℝ) (hu : 0 < u) :
    ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant D.weights)) u W B ∧
        CorrectGramDecorations D W B := by
  obtain ⟨W,B,h,hdec⟩ := firstStepFamily_uniformGram
    (firstStepFamilyFixed D.weights) D.weights u hu ⟨D,rfl⟩
  simpa only [CorrectGramRepresentation, CorrectGramDecorations,
    FirstStepFamilyGramRepresentation, FirstStepFamilyGramDecorations,
    firstStepFamilyFixed_covariance, firstStepFamilyFixedConstants] using ⟨W,B,h,hdec⟩

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamilyFixed_recovers`

Verbatim Lean statement:

```lean
theorem firstStepFamilyFixed_recovers (D : FirstIntegrationCutoff)
    (u : ℝ) (hu : 0 < u) :
    ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant D.weights)) u W B ∧
        CorrectGramDecorations D W B
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
-/
