-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.RootedPolymerConvergence

/-!
# Finite polymer cluster expansion interfaces

The coefficient definitions and finite statements used to assemble the countable cluster
expansion of Friedli–Velenik, Chapter 5.
-/

@[expose] public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open scoped BigOperators

/-- The incompatibility relation of a polymer gas (Friedli–Velenik, Chapter 5). -/
abbrev PolymerRel (P : Type) := P → P → Prop

/-- A hard-core incompatibility relation is reflexive and symmetric
(Friedli–Velenik, Chapter 5). -/
abbrev HardCore {P : Type} (I : PolymerRel P) :=
  (∀ x, I x x) ∧ (∀ x y, I x y → I y x)

/-- Alternating sign of the connected coefficient on a tuple with one root and `n` free slots
(Friedli–Velenik, Chapter 5). -/
def UrsellAlternatingSign : Prop := ∀ (P : Type) (I : PolymerRel P), HardCore I →
  ∀ (n : ℕ) (x : Fin (n+1) → P),
    ursellCoefficient I x = (-1 : ℂ)^n * (‖ursellCoefficient I x‖ : ℂ)

/-- The degree-`n` coefficient of the finite polymer partition polynomial
(Friedli–Velenik, Chapter 5). -/
def polymerPartitionCoeff {P : Type} [Fintype P] (I : PolymerRel P) (w : P → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ s ∈ Finset.univ.powersetCard n,
    if compatibleFamily I s then ∏ x ∈ s, w x else 0

/-- The degree-`n` rooted cluster coefficient, with factorial normalization over the free slots
(Friedli–Velenik, Chapter 5). -/
def rootedClusterCoeff {P : Type} [Fintype P] (I : PolymerRel P) (w : P → ℂ) (r : P) (n : ℕ) : ℂ :=
  (∑ y : Fin n → P, ursellCoefficient I (Fin.cons r y) * ∏ i, w (y i)) / n.factorial

/-- Activities after deleting the polymers incompatible with the marked polymer
(Scott–Sokal, finite deletion identity (3.5)). -/
def maskedActivity {P : Type} (I : PolymerRel P) (w : P → ℂ) (r x : P) : ℂ := by
  classical
  exact if I x r then 0 else w x

/-- The marked-component convolution identifies the product of the partition and rooted series
with the partition series after deletion (Scott–Sokal, finite deletion identity (3.5)). -/
def MarkedComponentConvolution : Prop := ∀ (P : Type) [Fintype P] (I : PolymerRel P), HardCore I →
  ∀ (w : P → ℂ) (r : P) (n : ℕ),
    (∑ i ∈ Finset.range (n+1), polymerPartitionCoeff I w i * rootedClusterCoeff I w r (n-i)) = polymerPartitionCoeff I (maskedActivity I w r) n

/-- The finite Kotecký–Preiss rooted bound and exponential identity
(Friedli–Velenik, Chapter 5, Theorem 5.4). -/
def FiniteKoteckyPreiss : Prop := ∀ (P : Type) [Fintype P] (I : PolymerRel P) (w : P → ℂ) (a : P → ℝ),
  HardCore I → (∀ x, 0 < a x) → rootedKPCondition I w a →
  rootedClusterBound I w a ∧
    Complex.exp (finiteClusterSeries I w Finset.univ) = finitePolymerPartition I w Finset.univ

end TiltedIsing.Impl.ClusterExpansion
