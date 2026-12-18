-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedCollectionNode
public import TiltedIsing.Impl.RG.MarkedLabelExtraction

/-! # The physical labelled marked insertion and its thin/fat split

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Witnesses, unordered disjoint
collections and thin/fat labels are finite summation variables. The
underlying output U is the only coefficient argument.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Thin/fat labels are a subset T of the unordered pattern family F
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
abbrev PeriodicMarkedLabel (n Θ₁ Θ₂ : ℕ+) :=
  Σ _W : Finset (PeriodicTile n Θ₁ Θ₂),
    Σ _F : Finset (Finset (PeriodicTile n Θ₁ Θ₂)), Finset (Finset (PeriodicTile n Θ₁ Θ₂))

/-- Every eligible marked overlap decomposition with each thin/fat label allocation once. -/
def periodicMarkedLabels {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (PeriodicMarkedLabel n Θ₁ Θ₂) :=
  (periodicMarkedWitnessesIn K β root s U).sigma fun W =>
    (periodicMarkedOverlapCollections ρ W U).sigma fun F => F.powerset

/-- Product of the physical coefficients for one label allocation. -/
def periodicMarkedLabelWeight {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (j : PeriodicMarkedLabel n Θ₁ Θ₂) : ℝ :=
  (∏ P ∈ j.2.2, periodicMarkedThinActivity ρ β hR P) *
    ∏ P ∈ j.2.1 \ j.2.2, periodicMarkedFatActivity ρ β hR P

/-- The exact thin-labelled mass, including every member once (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedLabelMass {n Θ₁ Θ₂ : ℕ+} (j : PeriodicMarkedLabel n Θ₁ Θ₂) : ℝ :=
  ∑ P ∈ j.2.2, (P.card : ℝ)

/-- Expanding the enhancement gives the actual source sum over labels. -/
theorem periodicMarkedEnhancedInsertion_eq_labels {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (A : ℝ) :
    periodicMarkedEnhancedInsertion K β ρ hR root s U A =
      ∑ j ∈ periodicMarkedLabels K β ρ root s U,
        Real.exp (A / 2 * periodicMarkedLabelMass j) * periodicMarkedLabelWeight ρ β hR j := by
  exact markedSigmaExpansion (periodicMarkedWitnessesIn K β root s U)
    (fun W => periodicMarkedOverlapCollections ρ W U)
    (periodicMarkedThinActivity ρ β hR) (periodicMarkedFatActivity ρ β hR) Finset.card A

/-- The full absolute merged coefficient (Lemma 4.12 [`lem:marked-union-envelopes`]), before allocating labels. -/
def periodicMarkedCoefficient {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  periodicMarkedEnhancedInsertion K β ρ hR root s U 0

/-- Thin allocation includes equality at δβ m (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedThinCoefficient {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  ∑ j ∈ (periodicMarkedLabels K β ρ root s U).filter
    (fun j => historyThinThreshold β * U.card ≤ periodicMarkedLabelMass j),
      periodicMarkedLabelWeight ρ β hR j

/-- Fat allocation is the complementary strict thin-mass inequality. -/
def periodicMarkedFatCoefficient {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : ℝ :=
  ∑ j ∈ (periodicMarkedLabels K β ρ root s U).filter
    (fun j => ¬ historyThinThreshold β * U.card ≤ periodicMarkedLabelMass j),
      periodicMarkedLabelWeight ρ β hR j

/-- The finite numerical split, before inserting the physical collection budget. -/
theorem periodicMarked_split_of_enhancedBound {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (A e : ℝ) (hA : 0 ≤ A)
    (hb : periodicMarkedEnhancedInsertion K β ρ hR root s U A ≤ Real.exp (e * U.card)) :
    periodicMarkedCoefficient K β ρ hR root s U =
      periodicMarkedThinCoefficient K β ρ hR root s U + periodicMarkedFatCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedThinCoefficient K β ρ hR root s U ∧
    0 ≤ periodicMarkedFatCoefficient K β ρ hR root s U ∧
    periodicMarkedThinCoefficient K β ρ hR root s U ≤
      Real.exp ((e - A * historyThinThreshold β / 2) * U.card) ∧
    periodicMarkedFatCoefficient K β ρ hR root s U ≤ Real.exp (e * U.card) := by
  have hb' := hb
  rw [periodicMarkedEnhancedInsertion_eq_labels] at hb'
  have hx := markedLabelExtraction (periodicMarkedLabels K β ρ root s U)
    (periodicMarkedLabelWeight ρ β hR) periodicMarkedLabelMass A (historyThinThreshold β) U.card e hA
    (fun j _ => by dsimp [periodicMarkedLabelWeight,periodicMarkedThinActivity,periodicMarkedFatActivity]; positivity)
    (fun j _ => Finset.sum_nonneg (fun P _ => Nat.cast_nonneg _)) hb'
  have hfull : periodicMarkedCoefficient K β ρ hR root s U =
      ∑ j ∈ periodicMarkedLabels K β ρ root s U, periodicMarkedLabelWeight ρ β hR j := by
    unfold periodicMarkedCoefficient
    rw [periodicMarkedEnhancedInsertion_eq_labels]
    simp only [zero_div,zero_mul,Real.exp_zero,one_mul]
  rw [hfull]
  exact hx

end
end TiltedIsing.Impl.RG
