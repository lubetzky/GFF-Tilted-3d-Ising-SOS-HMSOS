-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicFiberPartition

/-! # Restricting the regrouped physical gas to canonical matching collections

§4.1.1 [`sec:canonical-extension`]. Nonzero component coefficients force connected patterns
in the given matching. Its disjoint tile and triangle-support tests agree.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance physicalPatternGasTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance physicalPatternGasVertexFintype : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- A nonzero unrestricted component coefficient supplies an actual
connected source summand and therefore an actual pattern in the matching. -/
theorem coefficient_nonzero_pattern (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (hβ : 0 < β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hp : coefficient φ β hR Set.univ P ≠ 0) :
    P ⊆ canonicalMatchingTiles φ.matching.descend ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  have hex : ∃ F, Summand φ β hR P F := by
    by_contra hn
    apply hp
    apply ENNReal.tsum_eq_zero.mpr
    intro F
    have hnot : ¬ (Summand φ β hR P F ∧ ∀ D ∈ F, D ∈ Set.univ) :=
      fun h => hn ⟨F,h.1⟩
    exact if_neg hnot
  obtain ⟨F,hF⟩ := hex
  refine ⟨?_,mixedSummand_pattern_connected φ β hR hβ P F hF⟩
  intro e he
  apply referenceTiles_subset_canonicalMatching φ
  rw [← hF.2.2.2.2] at he
  exact mixedFamilyPattern_subset_tiling φ β hR F he

/-- The finite source matching collections are exactly the disjoint-tile
collections all of whose patterns occur and are connected. -/
def physicalCollectionEquiv
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    {G : DisjointPatternCollection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) //
      ∀ P ∈ G.val, P ⊆ canonicalMatchingTiles M ∧
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected} ≃
      ↥(canonicalCompletionCollections M) where
  toFun G := ⟨G.val.val,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · intro P hP
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr (G.property P hP).1,(G.property P hP).2⟩
    · intro P hP Q hQ hne
      exact (canonicalMatchingTiles_supportDisjoint_iff M P Q
        (G.property P hP).1 (G.property Q hQ).1).mpr (G.val.property hP hQ hne)⟩
  invFun F := by
    have hF := Finset.mem_filter.mp F.property
    have hP (P) (hP : P ∈ F.val) : P ⊆ canonicalMatchingTiles M ∧
        ((honeycombTorus n Θ₁ Θ₂).induce
          (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
      have hp : P ∈ canonicalCompletionPatterns M := Finset.mem_powerset.mp hF.1 hP
      simpa only [canonicalCompletionPatterns,Finset.mem_filter,Finset.mem_powerset] using hp
    refine ⟨⟨F.val,?_⟩,hP⟩
    intro P hp Q hq hne
    exact (canonicalMatchingTiles_supportDisjoint_iff M P Q (hP P hp).1 (hP Q hq).1).mp
      (hF.2 hp hq hne)
  left_inv G := by apply Subtype.ext; rfl
  right_inv F := rfl

/-- Exact support-gas-to-matching-pattern identity, retaining all actual
periodic coefficients and their original activity products. -/
theorem periodicSupportGas_eq_matchingPatternSum
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (hβ : 0 < β) :
    hmsosSupportGas φ β Set.univ =
      ∑ F ∈ canonicalCompletionCollections φ.matching.descend,
        ∏ P ∈ F, periodicHmsosCoefficient β φ
          (historyBudget β) (historyLength β) (historyRadius β) hR P := by
  classical
  let M := φ.matching.descend
  let S : Set (DisjointPatternCollection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) :=
    {G | ∀ P ∈ G.val, P ⊆ canonicalMatchingTiles M ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected}
  rw [(mixedGas_grouping φ β hR Set.univ).2]
  have hrestrict : (∑' G : S, ∏ P ∈ G.val.val, coefficient φ β hR Set.univ P) =
      ∑' G : DisjointPatternCollection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂),
        ∏ P ∈ G.val, coefficient φ β hR Set.univ P := by
    apply tsum_subtype_eq_of_support_subset
      (f := fun G : DisjointPatternCollection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) =>
        ∏ P ∈ G.val, coefficient φ β hR Set.univ P) (s := S)
    intro G hG P hP
    apply coefficient_nonzero_pattern φ β hR hβ P
    intro hz
    exact hG (Finset.prod_eq_zero hP hz)
  rw [← hrestrict]
  let e := physicalCollectionEquiv M
  trans ∑' F : ↥(canonicalCompletionCollections M),
    ∏ P ∈ F.val, coefficient φ β hR Set.univ P
  · exact e.tsum_eq (fun F => ∏ P ∈ F.val, coefficient φ β hR Set.univ P)
  · rw [tsum_fintype]
    trans ∑ F ∈ canonicalCompletionCollections M, ∏ P ∈ F, coefficient φ β hR Set.univ P
    · exact Finset.sum_coe_sort (canonicalCompletionCollections M)
        (fun F => ∏ P ∈ F, coefficient φ β hR Set.univ P)
    · apply Finset.sum_congr rfl
      intro F hF
      apply Finset.prod_congr rfl
      intro P hP
      exact coefficient_univ_eq φ β hR P

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
