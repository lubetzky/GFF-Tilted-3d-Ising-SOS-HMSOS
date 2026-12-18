-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.PNat.Basic
public import TiltedIsing.Frozen.Defs.TestPairing
public import TiltedIsing.Frozen.Defs.GffCovariance
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import TiltedIsing.Frozen.V2.Defs.PinnedMode

/-!
# `TiltedIsing.V2.LocalGffLimit`

Source: the paper, Theorem 1, convergence in
`H^{-s}_loc` modulo constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

/-- Convergence in law in `H^{-s}_loc` modulo constants for every `s > 0` (§1 [`sec:intro`]): for
every smooth compactly supported nonnegative `ψ` of integral one fixing the constant, every window
family and every `s > 0`, the `ψ`-pinned window arrays of the centered rescaled fields `𝔥_k`
(`eq:test-field`) are realized in `LocalField s χ` and converge in law there to a law whose
finite-dimensional marginals are those of `σ · GFF ∘ L` on the same pinned modes. -/
def LocalGffLimit (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ u, ψ u = 1 → (∀ u, 0 ≤ ψ u) →
  ∀ χ, IsWindowCutoff χ → ∀ s : ℝ, 0 < s →
    ∃ X : ℕ+ → (ℤ × ℤ → ℤ) → LocalField s χ,
    ∃ γ : ProbabilityMeasure (LocalField s χ),
      (∀ k h j i, (X k h).coord j i =
        testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode s ψ χ j i) h) ∧
      TendstoInDistribution X atTop id (fun _ ↦ (μ : Measure (ℤ × ℤ → ℤ)))
        (γ : Measure (LocalField s χ)) ∧
      ∀ (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)),
        (γ : Measure (LocalField s χ)).map
            (fun z ↦ (WithLp.toLp 2 (fun a ↦ z.coord (ji a).1 (ji a).2) :
              EuclideanSpace ℝ (Fin m))) =
          multivariateGaussian 0 (Matrix.of fun a b ↦ gffCovariance σ L
            (pinnedMode s ψ χ (ji a).1 (ji a).2) (pinnedMode s ψ χ (ji b).1 (ji b).2))

end TiltedIsing.V2

end
