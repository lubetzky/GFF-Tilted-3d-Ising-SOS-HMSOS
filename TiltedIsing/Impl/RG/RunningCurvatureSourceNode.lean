-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureNode
public import TiltedIsing.Impl.RG.RunningCurvatureAbsorption

/-! # Curvature after running field normalization

Source node Lemma 5.20 [`lem:running-curvature`].
The gain applies to squared Gram norms. Constants precede
all prescribed histories. The last conjunct is the source's assertion
about the common multiplier produced by absorbing a small quadratic jet.
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The complete running-curvature node, including admissibility of the
source cutoff multipliers after quadratic-jet absorption. Gram vector
norms are bounded by the square root of the gain, as specified.
-/
theorem runningCurvatureNode
    (D : InfraredShellData) (δ A R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hR : 0 < R) :
    (∃ τ : ℝ, 0 < τ ∧
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ base : ℕ, infraredScale D base ≤ τ →
      ∀ (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ),
        RunningCurvatureHistory δ A R ε Z a →
        RunningCurvatureSpatialEstimates D base ε Z a m C c) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ base : ℕ, infraredScale D base ≤ τ →
      ∀ (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ),
        RunningCurvatureHistory δ A R ε Z a → ∀ k flavor,
        HasInfraredGramRepresentation D (base + k)
          (shellInverseFourier
            (runningCurvatureDifferenceMultiplier D (base + k) flavor (a k flavor) (Z k)))
          (C * Real.sqrt (runningCurvatureGain D base ε k * infraredScale D (base + k))))) ∧
    (∃ K R : ℝ, 0 < K ∧ 0 < R ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      RunningCurvatureMultiplierBounds (1 / 2) K R
        (runningScalarAbsorptionMultiplier (fun q => (D.chi q : ℂ)) z) ∧
      ∀ j, RunningCurvatureMultiplierBounds (1 / 2) K R
        (runningScalarAbsorptionMultiplier (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) z)) := by
  exact ⟨runningCurvature_uniform_source_estimates D δ A R hδ hA hR,
    runningScalarAbsorption_source_cutoff_bounds D⟩

end TiltedIsing.Impl.RG
