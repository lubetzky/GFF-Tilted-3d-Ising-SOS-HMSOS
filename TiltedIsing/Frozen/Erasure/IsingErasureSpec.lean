-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
/-
Source-facing declaration of the TiltedIsing formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TiltedIsing.Impl.Erasure.IsingErasureSpecProvider
public import TiltedIsing.Frozen.Defs.IsingErasure
public import TiltedIsing.Frozen.Defs.IsErasureBond
public import TiltedIsing.Frozen.Defs.UnitVec
public import TiltedIsing.Frozen.Defs.TiltedConfigs

/-!
# `TiltedIsing.isingErasure_spec`

Characterization of the surface erasure of `def:ising-erasure` (Definition 2.16 [`def:ising-erasure`]).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Characterization of the surface erasure (`def:ising-erasure`): `isingErasure n Θ₁ Θ₂ M σ` is
periodic, its disagreement set is exactly `F_*`, it is occupied at the lower end, and it is the only
configuration with these three properties. -/
theorem isingErasure_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    ((∀ c : ℤ × ℤ × ℤ,
        isingErasure n Θ₁ Θ₂ M σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
            isingErasure n Θ₁ Θ₂ M σ c ∧
          isingErasure n Θ₁ Θ₂ M σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
            isingErasure n Θ₁ Θ₂ M σ c) ∧
      (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
        isingErasure n Θ₁ Θ₂ M σ b'.1 ≠ isingErasure n Θ₁ Θ₂ M σ (b'.1 + unitVec b'.2) ↔
          IsErasureBond n Θ₁ Θ₂ M σ b') ∧
      isingErasure n Θ₁ Θ₂ M σ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) ∧
    ∀ τ : ℤ × ℤ × ℤ → Bool,
      ((∀ c : ℤ × ℤ × ℤ,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
          τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ IsErasureBond n Θ₁ Θ₂ M σ b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) →
      τ = isingErasure n Θ₁ Θ₂ M σ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TiltedIsing.Impl.isingErasure_spec n Θ₁ Θ₂ M σ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TiltedIsing

end
-- FROZEN_ANCHOR_SUFFIX_END
