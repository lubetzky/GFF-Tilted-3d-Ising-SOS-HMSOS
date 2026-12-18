-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureNode
import Mathlib.Tactic

/-! # Complex normalization histories for running curvature

Lemma 5.20 [`lem:running-curvature`]. The normalization product estimates
apply to the moduli of the complex cumulative factors.
-/

public section
namespace TiltedIsing.Impl.RG

/-- A complex ratio bound gives the real ratio bound on the moduli,
by the reverse triangle inequality. -/
theorem runningNormalization_norm_ratio_bound {Z : ℕ → ℂ} {ε : ℝ}
    (hZ : ∀ k, ‖Z (k + 1) / Z k - 1‖ ≤ ε) :
    ∀ k, |‖Z (k + 1)‖ / ‖Z k‖ - 1| ≤ ε := by
  intro k
  rw [← norm_div, ← norm_one (α := ℂ)]
  exact (abs_norm_sub_norm_le _ _).trans (hZ k)

/-- The curvature parameter on a complex history has the same size
gain as the corresponding parameter on the history of moduli. -/
theorem runningCurvature_complexRatio_le_gain {Z : ℕ → ℂ} {ε : ℝ}
    (hε : ε < 1) (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, ‖Z (k + 1) / Z k - 1‖ ≤ ε)
    (D : InfraredShellData) (base k : ℕ) :
    0 < ‖Z k‖ ∧
      ‖(infraredScale D (base + k) : ℂ) / Z k‖ ≤ runningCurvatureGain D base ε k := by
  have h₀ : ‖Z 0‖ = 1 := by rw [hZ₀, norm_one]
  have hr : ∀ k, |‖Z (k + 1)‖ / ‖Z k‖ - 1| ≤ ε :=
    runningNormalization_norm_ratio_bound hZ
  have hs : 0 < infraredScale D base := div_pos D.dStar.property (by positivity)
  refine ⟨(runningNormalization_lower_bound hε (Z := fun i => ‖Z i‖) h₀ hr k).1, ?_⟩
  rw [runningCurvatureScale_add, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hs (by positivity))]
  unfold runningCurvatureGain
  rw [← runningCurvatureRatio_eq_rpow hε]
  exact runningCurvatureRatio_bound hε hs.le (Z := fun i => ‖Z i‖) h₀ hr k

end TiltedIsing.Impl.RG

