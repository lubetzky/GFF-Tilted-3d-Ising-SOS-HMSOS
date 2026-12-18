-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedNumerics

/-! # Extracting the geometry of a marked fat summand

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] chooses one contributing labelled summand, retains its
witness and fat constituents, and charges at most twice the merged mass.
The lemmas here work with the actual finite physical insertion sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
attribute [local instance] Classical.propDecidable
local instance markedFatSummandTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance markedFatSummandVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A nonzero fat insertion has an actual contributing label allocation
with the strict thin-mass cutoff of the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem periodicMarkedFatCoefficient_exists_label {n Θ₁ Θ₂ : ℕ+}
    {K β : ℝ} {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {hR : 2 ≤ historyRadius β} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    {s : ℕ} {U : Finset (PeriodicTile n Θ₁ Θ₂)}
    (h : periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0) :
    ∃ j ∈ periodicMarkedLabels K β ρ root s U,
      periodicMarkedLabelMass j < historyThinThreshold β * U.card ∧
      periodicMarkedLabelWeight ρ β hR j ≠ 0 := by
  obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨j, (Finset.mem_filter.mp hj).1,
    lt_of_not_ge (Finset.mem_filter.mp hj).2, hw⟩

/-- Every fat-labelled factor of a contributing product is nonzero. -/
theorem periodicMarkedLabelWeight_fat_ne_zero {n Θ₁ Θ₂ : ℕ+}
    {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {β : ℝ} {hR : 2 ≤ historyRadius β} {j : PeriodicMarkedLabel n Θ₁ Θ₂}
    (hj : periodicMarkedLabelWeight ρ β hR j ≠ 0)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : P ∈ j.2.1 \ j.2.2) :
    periodicMarkedFatActivity ρ β hR P ≠ 0 := by
  exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hj).2) P hP

/-- Membership of the literal summation indices recovers the source
witness, disjoint collection, and union identity (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem periodicMarkedLabel_data {n Θ₁ Θ₂ : ℕ+}
    {K β : ℝ} {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} {s : ℕ}
    {U : Finset (PeriodicTile n Θ₁ Θ₂)} {j : PeriodicMarkedLabel n Θ₁ Θ₂}
    (hj : j ∈ periodicMarkedLabels K β ρ root s U) :
    j.1 ⊆ U ∧ periodicTilePattern n Θ₁ Θ₂ j.1 ∈ markedWitnessFamily K β n Θ₁ Θ₂ ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ j.1 ∧ s ≤ j.1.card ∧
    j.2.1 ∈ periodicMarkedDisjointCollections ρ U ∧ j.2.2 ⊆ j.2.1 ∧
    j.1 ∪ j.2.1.biUnion id = U := by
  obtain ⟨hW, hj'⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hF, hT⟩ := Finset.mem_sigma.mp hj'
  obtain ⟨hWU, hWmem, hroot, hsize⟩ := Finset.mem_filter.mp hW
  simp only [periodicMarkedOverlapCollections, Finset.mem_filter] at hF
  obtain ⟨hF, hover, hunion⟩ := hF
  exact ⟨Finset.mem_powerset.mp hWU, hWmem, hroot, hsize, hF,
    Finset.mem_powerset.mp hT, hunion⟩

/-- The witness plus the fat constituents has mass at most 2|U|,
without assuming disjointness from the witness (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem periodicMarkedLabel_fat_sizeSum_le {n Θ₁ Θ₂ : ℕ+}
    {K β : ℝ} {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} {s : ℕ}
    {U : Finset (PeriodicTile n Θ₁ Θ₂)} {j : PeriodicMarkedLabel n Θ₁ Θ₂}
    (hj : j ∈ periodicMarkedLabels K β ρ root s U) :
    j.1.card + (∑ P ∈ j.2.1 \ j.2.2, P.card) ≤ 2 * U.card := by
  have hd := periodicMarkedLabel_data (K := K) (β := β) (ρ := ρ)
    (root := root) (s := s) (U := U) (j := j) hj
  have hW := Finset.card_le_card hd.1
  have hF := periodicMarkedDisjointCollections_size hd.2.2.2.2.1
  have hsub : (∑ P ∈ j.2.1 \ j.2.2, P.card) ≤ ∑ P ∈ j.2.1, P.card :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  omega

/-- Every fat constituent is a genuine coefficient pattern with a
connected support and lies inside the merged pattern. -/
theorem periodicMarkedLabel_fat_pattern {n Θ₁ Θ₂ : ℕ+}
    {K β : ℝ} {ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} {s : ℕ}
    {U : Finset (PeriodicTile n Θ₁ Θ₂)} {j : PeriodicMarkedLabel n Θ₁ Θ₂}
    (hj : j ∈ periodicMarkedLabels K β ρ root s U)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : P ∈ j.2.1 \ j.2.2) :
    P ⊆ U ∧ P ∈ periodicMarkedPatterns ρ := by
  have hd := periodicMarkedLabel_data (K := K) (β := β) (ρ := ρ)
    (root := root) (s := s) (U := U) (j := j) hj
  have hF := hd.2.2.2.2.1
  unfold periodicMarkedDisjointCollections at hF
  simp only [Finset.mem_filter, Finset.mem_powerset] at hF
  have hP' := hF.1 (Finset.mem_sdiff.mp hP).1
  simp only [Finset.mem_filter] at hP'
  exact ⟨hP'.2,hP'.1⟩

/-- Nonzero marked fat support supplies six-class presentations for its
witness and every fat constituent, with the budgets, before taking
any class unions. The constant is uniform over references and tori. -/
theorem periodicMarkedFatCoefficient_constituents :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (K : ℝ)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (PeriodicTile n Θ₁ Θ₂)),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0 →
      ∃ j ∈ periodicMarkedLabels K β ρ root s U,
        periodicMarkedLabelMass j < historyThinThreshold β * U.card ∧
        periodicTilePattern n Θ₁ Θ₂ j.1 ∈ markedWitnessFamily K β n Θ₁ Θ₂ ∧
        (∀ P ∈ j.2.1 \ j.2.2,
          periodicTilePattern n Θ₁ Θ₂ P ∈ markedWitnessFamily C β n Θ₁ Θ₂) ∧
        j.1.card + (∑ P ∈ j.2.1 \ j.2.2, P.card) ≤ 2 * U.card := by
  obtain ⟨C,c,hC,hc,h⟩ := periodicMixedFatCoefficient_mem_markedWitnessFamily
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [h] with β hβ
  obtain ⟨hR,hβ⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ K ρ root s U hsys hfat
  obtain ⟨j,hj,hm,hw⟩ := periodicMarkedFatCoefficient_exists_label hfat
  refine ⟨j,hj,hm,(periodicMarkedLabel_data hj).2.1,?_,periodicMarkedLabel_fat_sizeSum_le hj⟩
  intro P hP
  have hd := periodicMarkedLabel_fat_pattern hj hP
  have hconn := (Finset.mem_filter.mp hd.2).2.2.2
  have hn := periodicMarkedLabelWeight_fat_ne_zero hw hP
  have hcoeff : periodicMixedFatCoefficient (ρ P) (periodicHmsosDefectActivity (ρ P) β)
      (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≠ 0 := by
    intro hz
    apply hn
    simp only [periodicMarkedFatActivity, hz, ENNReal.toReal_zero]
  exact hβ n Θ₁ Θ₂ (ρ P) hsys _ P hconn hcoeff

end
end TiltedIsing.Impl.RG
end
