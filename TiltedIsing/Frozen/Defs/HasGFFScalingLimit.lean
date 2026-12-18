-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic
public import TiltedIsing.Frozen.Defs.TestPairing
public import TiltedIsing.Frozen.Defs.GffCovariance

/-!
# `TiltedIsing.HasGFFScalingLimit`

Source: the paper, Theorem 1(ii) [`thm:gff-limits`], and §1 [`sec:intro`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The centered rescaled height fields of `μ` converge, modulo additive constants, to
`s · GFF ∘ L` (Theorem 1(ii)): for every finite family of smooth compactly supported test
functions of integral zero, the pairings `eq:test-field` converge jointly in law, as `k → ∞`,
to the centered Gaussian vector with the covariance of `s · GFF ∘ L`. -/
def HasGFFScalingLimit (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ),
    (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧ ∫ u, f j u = 0) →
      (Matrix.of fun i j ↦ gffCovariance s L (f i) (f j)).PosSemidef ∧
      TendstoInDistribution
        (fun (k : ℕ+) (h : ℤ × ℤ → ℤ) ↦
          (WithLp.toLp 2 (fun j ↦ testPairing μ k (f j) h) : EuclideanSpace ℝ (Fin m)))
        atTop id (fun _ ↦ (μ : Measure (ℤ × ℤ → ℤ)))
        (multivariateGaussian 0 (Matrix.of fun i j ↦ gffCovariance s L (f i) (f j)))

end TiltedIsing

end
