-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatSummand

/-! # Arbitrary-envelope finite collection and label estimates

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. These constructions use arbitrary nonnegative activities
on the existing physical pattern universe. All geometric summation tests
are identical to those for the physical coefficients.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance arbitraryMarkedCollectionsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The exact physical collection inequality, with its defined supremum,
eq. (4.10) [`eq:disjoint-collection-budget`]. Activity smallness is proved independently, not assumed. -/
theorem arbitraryMarked_disjointCollectionBudget_of_rootBound {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (w : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ) (a ζ : ℝ) (hζ : 0 ≤ ζ)
    (hw : ∀ P, 0 ≤ w P) (ha : 0 ≤ a)
    (hr : ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
        w P * Real.exp (-ζ * P.card)) ≤ a)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∑ F ∈ periodicMarkedDisjointCollections ρ U,
      ∏ P ∈ F, w P) ≤
      Real.exp ((ζ + 2 * a) * U.card) := by
  let d := fun P => w P * Real.exp (-ζ * P.card)
  let S := (periodicMarkedPatterns ρ).filter (fun P => P ⊆ U)
  have hd (P) : 0 ≤ d P := mul_nonneg (hw P) (Real.exp_nonneg _)
  have hsum : (∑ P ∈ S, d P) ≤ 2 * U.card * a := by
    apply periodicMarked_dampedSum_le ρ U d a ha hd
    intro v
    convert hr v using 1 <;> congr 1 <;> ext P <;> simp only [Finset.mem_filter]
  have hsplit (F) : (∏ P ∈ F, w P) =
      Real.exp (ζ * ∑ P ∈ F, (P.card : ℝ)) * ∏ P ∈ F, d P := by
    simp_rw [d,Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
    rw [mul_left_comm,← Real.exp_add]
    simp
  have hcomp (F) (hF : F ∈ periodicMarkedDisjointCollections ρ U) :
      (∏ P ∈ F, w P) ≤ Real.exp (ζ * U.card) * ∏ P ∈ F, d P := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun P _ => hd P)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hζ
    exact_mod_cast periodicMarkedDisjointCollections_size hF
  calc
    _ ≤ ∑ F ∈ periodicMarkedDisjointCollections ρ U,
        Real.exp (ζ * U.card) * ∏ P ∈ F, d P := Finset.sum_le_sum hcomp
    _ = Real.exp (ζ * U.card) * ∑ F ∈ periodicMarkedDisjointCollections ρ U, ∏ P ∈ F, d P :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (ζ * U.card) * ∑ F ∈ S.powerset, ∏ P ∈ F, d P := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Finset.sum_le_sum_of_subset_of_nonneg (by intro F hF; exact (Finset.mem_filter.mp hF).1)
      intro F _ _
      exact Finset.prod_nonneg fun P _ => hd P
    _ = Real.exp (ζ * U.card) * ∏ P ∈ S, (1 + d P) := by rw [Finset.prod_one_add]
    _ ≤ Real.exp (ζ * U.card) * Real.exp (∑ P ∈ S, d P) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum S hd) (Real.exp_nonneg _)
    _ ≤ Real.exp (ζ * U.card) * Real.exp (2 * U.card * a) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- An arbitrary nonnegative label allocation, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
def arbitraryMarkedLabelWeight {n Θ₁ Θ₂ : ℕ+}
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (j : PeriodicMarkedLabel n Θ₁ Θ₂) : ℝ :=
  (∏ P ∈ j.2.2, (ct P : ℝ)) * ∏ P ∈ j.2.1 \ j.2.2, (cf P : ℝ)

/-- The enhanced absolute insertion for arbitrary envelopes, eq. (4.11) [`eq:marked-collection-budget`]. -/
def arbitraryMarkedEnhancedInsertion {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A : ℝ) : ℝ :=
  ∑ W ∈ periodicMarkedWitnessesIn K β root s U,
    ∑ F ∈ periodicMarkedOverlapCollections ρ W U,
      ∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))

/-- The literal thin-label allocation, including equality at δβ|U|. -/
def arbitraryMarkedThinCoefficient {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : ℝ :=
  ∑ j ∈ (periodicMarkedLabels K β ρ root s U).filter
    (fun j => historyThinThreshold β * U.card ≤ periodicMarkedLabelMass j),
      arbitraryMarkedLabelWeight ct cf j

/-- The complementary fat-label allocation. -/
def arbitraryMarkedFatCoefficient {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) : ℝ :=
  ∑ j ∈ (periodicMarkedLabels K β ρ root s U).filter
    (fun j => ¬ historyThinThreshold β * U.card ≤ periodicMarkedLabelMass j),
      arbitraryMarkedLabelWeight ct cf j

/-- Every summand is retained exactly once by expanding the thin/fat labels. -/
theorem arbitraryMarkedEnhancedInsertion_eq_labels {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A : ℝ) :
    arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf A =
      ∑ j ∈ periodicMarkedLabels K β ρ root s U,
        Real.exp (A / 2 * periodicMarkedLabelMass j) * arbitraryMarkedLabelWeight ct cf j :=
  markedSigmaExpansion (periodicMarkedWitnessesIn K β root s U)
    (fun W => periodicMarkedOverlapCollections ρ W U)
    (fun P => (ct P : ℝ)) (fun P => (cf P : ℝ)) Finset.card A

/-- The arbitrary-envelope split extracted from its enhanced budget. -/
theorem arbitraryMarked_split_of_enhancedBound {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A e : ℝ) (hA : 0 ≤ A)
    (hb : arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf A ≤ Real.exp (e * U.card)) :
    arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf 0 =
      arbitraryMarkedThinCoefficient K β ρ root s U ct cf + arbitraryMarkedFatCoefficient K β ρ root s U ct cf ∧
    0 ≤ arbitraryMarkedThinCoefficient K β ρ root s U ct cf ∧
    0 ≤ arbitraryMarkedFatCoefficient K β ρ root s U ct cf ∧
    arbitraryMarkedThinCoefficient K β ρ root s U ct cf ≤
      Real.exp ((e - A * historyThinThreshold β / 2) * U.card) ∧
    arbitraryMarkedFatCoefficient K β ρ root s U ct cf ≤ Real.exp (e * U.card) := by
  rw [arbitraryMarkedEnhancedInsertion_eq_labels] at hb
  have hx := markedLabelExtraction (periodicMarkedLabels K β ρ root s U)
    (arbitraryMarkedLabelWeight ct cf) periodicMarkedLabelMass A (historyThinThreshold β) U.card e hA
    (fun j _ => by unfold arbitraryMarkedLabelWeight; positivity)
    (fun j _ => Finset.sum_nonneg (fun P _ => Nat.cast_nonneg _)) hb
  rw [arbitraryMarkedEnhancedInsertion_eq_labels]
  simp only [zero_div,zero_mul,Real.exp_zero,one_mul]
  unfold arbitraryMarkedThinCoefficient arbitraryMarkedFatCoefficient
  exact hx

/-- Dropping overlap and reconstruction pays one disjoint-collection bound
per eligible witness; the activities are arbitrary. -/
theorem arbitraryMarkedEnhancedInsertion_le_of_rootBound {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂))
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal) (A a ζ : ℝ) (hζ : 0 ≤ ζ) (ha : 0 ≤ a)
    (hr : ∀ v, (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
        ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)) * Real.exp (-ζ * P.card)) ≤ a) :
    arbitraryMarkedEnhancedInsertion K β ρ root s U ct cf A ≤
      (periodicMarkedWitnessesIn K β root s U).card * Real.exp ((ζ + 2*a) * U.card) := by
  let w := fun P => (ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hinner (W) (hW : W ∈ periodicMarkedWitnessesIn K β root s U) :
      (∑ F ∈ periodicMarkedOverlapCollections ρ W U, ∏ P ∈ F, w P) ≤
        Real.exp ((ζ + 2*a) * U.card) := by
    apply le_trans _ (arbitraryMarked_disjointCollectionBudget_of_rootBound ρ w a ζ hζ hw ha hr U)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro F hF
      have hj : (⟨W,⟨F,∅⟩⟩ : PeriodicMarkedLabel n Θ₁ Θ₂) ∈ periodicMarkedLabels K β ρ root s U :=
        Finset.mem_sigma.mpr ⟨hW,Finset.mem_sigma.mpr ⟨hF,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
      exact (periodicMarkedLabel_data hj).2.2.2.2.1
    · intro F _ _
      exact Finset.prod_nonneg (fun P _ => hw P)
  unfold arbitraryMarkedEnhancedInsertion
  exact (Finset.sum_le_sum (fun W hW => hinner W hW)).trans_eq (by simp)

end
end TiltedIsing.Impl.RG
end
