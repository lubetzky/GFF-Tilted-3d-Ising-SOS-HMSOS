-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedCollections
public import TiltedIsing.Impl.RG.MarkedCollectionBudget

/-! # The marked witness factor on direction-labelled physical patterns

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. A tile has its black endpoint as anchor. The decoding
below is injective on that source carrier, so the already proved 
witness count bounds physical witnesses without counting presentations.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- Black anchoring is the validity condition for the physical tile codes
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def PeriodicBlackAnchored {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Prop :=
  ∀ e ∈ P, e.1.2 = true

/-- Positive physical periods distinguish all three oriented edges at a black triangle. -/
theorem periodicTileEdge_injective_black {n Θ₁ Θ₂ : ℕ+}
    {e f : PeriodicTile n Θ₁ Θ₂} (he : e.1.2 = true) (hf : f.1.2 = true)
    (h : periodicTileEdge n Θ₁ Θ₂ e = periodicTileEdge n Θ₁ Θ₂ f) : e = f := by
  have hb : e.1 = f.1 := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · have hh := congrArg Prod.snd h.1
      simp [quotientNeighbor,he,hf] at hh
  apply Prod.ext hb
  apply quotientNeighbor_injective_positive n Θ₁ Θ₂ e.1
  rcases Sym2.eq_iff.mp h with h | h
  · simpa [hb] using h.2
  · have hh := congrArg Prod.snd h.1
    simp [quotientNeighbor,he,hf] at hh

/-- Decoding retains the number of tiles on the source carrier. -/
theorem periodicTilePattern_card_black {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : PeriodicBlackAnchored P) :
    (periodicTilePattern n Θ₁ Θ₂ P).card = P.card := by
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  exact periodicTileEdge_injective_black (hP e he) (hP f hf) h

/-- Decoding is injective on black-anchored finite patterns. -/
theorem periodicTilePattern_injective_black {n Θ₁ Θ₂ : ℕ+}
    {P Q : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : PeriodicBlackAnchored P)
    (hQ : PeriodicBlackAnchored Q)
    (h : periodicTilePattern n Θ₁ Θ₂ P = periodicTilePattern n Θ₁ Θ₂ Q) : P = Q := by
  have hsub {P Q : Finset (PeriodicTile n Θ₁ Θ₂)} (hP : PeriodicBlackAnchored P)
      (hQ : PeriodicBlackAnchored Q)
      (h : periodicTilePattern n Θ₁ Θ₂ P ⊆ periodicTilePattern n Θ₁ Θ₂ Q) : P ⊆ Q := by
    intro e he
    obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨e,he,rfl⟩))
    exact (periodicTileEdge_injective_black (hQ f hf) (hP e he) hfe) ▸ hf
  exact Finset.Subset.antisymm (hsub hP hQ h.subset) (hsub hQ hP h.symm.subset)

/-- Actual eligible witnesses inside U, with the duplicate-free family
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def periodicMarkedWitnessesIn {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (Finset (PeriodicTile n Θ₁ Θ₂)) :=
  U.powerset.filter fun W => periodicTilePattern n Θ₁ Θ₂ W ∈ markedWitnessFamily K β n Θ₁ Θ₂ ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ W ∧ s ≤ W.card

/-- Physical witnesses inject into the previously enumerated unordered witnesses. -/
theorem periodicMarkedWitnessesIn_card_le {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (hU : PeriodicBlackAnchored U) :
    (periodicMarkedWitnessesIn K β root s U).card ≤
      (markedWitnessesIn K β n Θ₁ Θ₂ root s (periodicTilePattern n Θ₁ Θ₂ U)).card := by
  have hblack (W) (hW : W ∈ periodicMarkedWitnessesIn K β root s U) : PeriodicBlackAnchored W :=
    fun e he => hU e ((Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1) he)
  apply Finset.card_le_card_of_injOn (periodicTilePattern n Θ₁ Θ₂)
  · intro W hW
    obtain ⟨hW,hmem,hroot,hsize⟩ := Finset.mem_filter.mp hW
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hmem,?_,?_,?_⟩
    · simpa only [periodicTilePattern_support] using hroot
    · rw [periodicTilePattern_card_black (fun e he => hU e (Finset.mem_powerset.mp hW he))]
      exact hsize
    · exact Finset.image_subset_image (Finset.mem_powerset.mp hW)
  · intro W hW V hV he
    exact periodicTilePattern_injective_black (hblack W hW) (hblack V hV) he

/-- The literal overlap and reconstruction test for an unordered pattern collection. -/
def periodicMarkedOverlapCollections {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (W U : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :=
  (periodicMarkedDisjointCollections ρ U).filter (fun F =>
    (∀ P ∈ F, (periodicPatternSupport n Θ₁ Θ₂ P ∩
      periodicPatternSupport n Θ₁ Θ₂ W).Nonempty) ∧ W ∪ F.biUnion id = U)

/-- The full enhanced overlap sum, with actual witnesses, support-disjoint
patterns, and the source overlap and union tests (eq. (4.11) [`eq:marked-collection-budget`]). -/
def periodicMarkedEnhancedInsertion {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (A : ℝ) : ℝ :=
  ∑ W ∈ periodicMarkedWitnessesIn K β root s U,
    ∑ F ∈ periodicMarkedOverlapCollections ρ W U,
      ∏ P ∈ F, periodicMarkedEnhancedActivity ρ β hR A P

/-- Dropping only overlap and reconstruction tests gives the source witness factor. -/
theorem periodicMarkedEnhancedInsertion_le_witnessFactor {n Θ₁ Θ₂ : ℕ+}
    (K β : ℝ) (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) (A ζ : ℝ) (hζ : 0 ≤ ζ) :
    periodicMarkedEnhancedInsertion K β ρ hR root s U A ≤
      (periodicMarkedWitnessesIn K β root s U).card *
        Real.exp ((ζ + 2 * periodicMarkedActivitySup ρ β hR A ζ) * U.card) := by
  have hinner (W : Finset (PeriodicTile n Θ₁ Θ₂)) :
      (∑ F ∈ periodicMarkedOverlapCollections ρ W U,
        ∏ P ∈ F, periodicMarkedEnhancedActivity ρ β hR A P) ≤
        Real.exp ((ζ + 2 * periodicMarkedActivitySup ρ β hR A ζ) * U.card) := by
    apply le_trans _ (periodicMarked_disjointCollectionBudget ρ β hR A ζ hζ U)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro F _ _
    apply Finset.prod_nonneg
    intro P _
    dsimp [periodicMarkedEnhancedActivity,periodicMarkedThinActivity,periodicMarkedFatActivity]
    positivity
  unfold periodicMarkedEnhancedInsertion
  exact (Finset.sum_le_sum (fun W _ => hinner W)).trans_eq (by simp)

end
end TiltedIsing.Impl.RG
