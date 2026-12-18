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
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.InBottomSlab
public import TiltedIsing.Frozen.Defs.InTopSlab
public import TiltedIsing.Frozen.Defs.UnitVec
public import TiltedIsing.Frozen.Defs.SameSpinComponent
public import TiltedIsing.Frozen.Defs.SamePlaquetteComponent
public import TiltedIsing.Frozen.Defs.PhaseGraph
public import TiltedIsing.Impl.PhaseTree.WellDefinedProvider

/-!
# `TiltedIsing.phaseTree_wellDefined`

Well-definedness of the surface erasure of `def:ising-erasure` (Definition 2.16 [`def:ising-erasure`]),
from `lem:phase-tree` (the proof of Lemma 2.9 [`lem:phase-tree`]).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- Well-definedness of the surface erasure of `def:ising-erasure` (the content of
`lem:phase-tree` that `def:ising-erasure` uses), for an Ising configuration on the tilted
cylinder with cutoff `M`. The cubes `(0, 0, -M - Θ₁ - Θ₂ - 1)` and `(0, 0, M + 1)` lie in the
bottom and top slabs.
1. The bottom slab lies in one spin component, the occupied lower-end vertex; likewise the top
   slab, the vacant upper-end vertex.
2. The phase graph is a finite tree.
3. Each plaquette component is incident to exactly two spin components, one of each sign: the
   occupied endpoints of its bonds lie in one spin component and the vacant endpoints in another.
4. No two plaquette components join the same pair of spin components; with 3, the tree has
   exactly one edge per plaquette component.
5. The path from the lower-end vertex to the upper-end vertex has odd length.
6. For every plaquette component `F` there is a unique periodic binary configuration `τ_F` whose
   disagreement set is exactly the lift of `F` and which is occupied at the lower end. -/
theorem phaseTree_wellDefined (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) :
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c →
      SameSpinComponent n Θ₁ Θ₂ σ c (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → SameSpinComponent n Θ₁ Θ₂ σ c (0, 0, (M : ℤ) + 1)) ∧
    (phaseGraph n Θ₁ Θ₂ σ).IsTree ∧ Finite (Quot (SameSpinComponent n Θ₁ Θ₂ σ)) ∧
    (∀ b b' : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + unitVec b.2) → σ b'.1 ≠ σ (b'.1 + unitVec b'.2) →
      SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
      (σ b.1 = σ b'.1 →
        SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1)) ∧
    (∀ b b' : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + unitVec b.2) → σ b'.1 ≠ σ (b'.1 + unitVec b'.2) →
      ((SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∨
        (SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1)) →
      SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
    (∀ p : (phaseGraph n Θ₁ Θ₂ σ).Walk
        (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
        (Quot.mk _ (0, 0, (M : ℤ) + 1)),
      p.IsPath → Odd p.length) ∧
    (∀ b : (ℤ × ℤ × ℤ) × Fin 3, σ b.1 ≠ σ (b.1 + unitVec b.2) →
      ∃! τ : ℤ × ℤ × ℤ → Bool,
        (∀ c : ℤ × ℤ × ℤ,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
          τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TiltedIsing.Impl.phaseTree_wellDefined n Θ₁ Θ₂ M σ hσ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TiltedIsing

end
-- FROZEN_ANCHOR_SUFFIX_END
