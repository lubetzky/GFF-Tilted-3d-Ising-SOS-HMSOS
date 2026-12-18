-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputSummands

/-! # Lifting every contributing periodic family into the output chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Each contributing support is lifted through the same
chart; taking a finite image does not merge distinct supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance outputFamilyLiftSiteEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
local instance outputFamilyLiftTorusEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputFamilyLiftSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputFamilyLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The planar summand's exact union puts each of its complete footprint
neighborhoods in the same anchored support chart. -/
theorem planarSummand_output_chart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (center : DiagonalPoint) (D : ℝ) (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+1) < (n : ℕ))
    (F : Finset (Finset Square))
    (hF : IsPlanarMixedSummand (periodicSortingPlanarReference φ) β hR
      (sortingOutputLift φ P center D) F) :
    ∀ S ∈ F, S ⊆ U ∧ footprintStackNeighborhood S ⊆ U ∧
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (footprintStackNeighborhood S) ∧
      enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ sortingOutputLift φ P center D := by
  intro S hS
  have he : enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ sortingOutputLift φ P center D := by
    intro e he
    rw [← hF.2.2.2.2]
    exact Finset.mem_biUnion.mpr ⟨S,hS,he⟩
  have hN := planarCandidate_neighborhood_subset_chart φ β hR P U center D hchart hperiod S he
  exact ⟨(fun _ hx => hN (footprintStack_support_mem_neighborhood S hx)),hN,hchart.1.mono hN,he⟩

/-- Every member of a periodic summand has its unique common-chart lift,
with its entire actual enlargement in the finite lifted output. -/
theorem periodicSummand_output_chart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (center : DiagonalPoint) (D : ℝ) (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hF : IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P F) :
    (∀ Q ∈ F, Q ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ∧
      ∀ S ∈ chartFamilyLift (periodicFootprintQuotient n Θ₁ Θ₂) U F,
        S ⊆ U ∧ footprintStackNeighborhood S ⊆ U ∧
          EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (footprintStackNeighborhood S) ∧
          enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ sortingOutputLift φ P center D := by
  classical
  have hlift (Q) (hQ : Q ∈ F) :
      Q ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) ∧
      let S := chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U Q
      S ⊆ U ∧ footprintStackNeighborhood S ⊆ U ∧
        EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (footprintStackNeighborhood S) ∧
        enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ sortingOutputLift φ P center D := by
    have hQP : periodicEnlargedFootprint φ Q (historyBudget β) (historyLength β)
        (historyRadius β) hR ⊆ P := by
      intro t ht
      rw [hF.2.2.2]
      exact Finset.mem_biUnion.mpr ⟨Q,hQ,ht⟩
    obtain ⟨S,hSU,hi,hNU,_,hST,_⟩ := periodicCandidate_lift_into_output φ β hR P U
      center D hchart hperiod hdiam hcenter Q (hF.1 Q hQ) hQP
    have hQi : Q ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
      rw [← hi]
      exact Finset.image_subset_image hSU
    have hs : chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U Q = S := by
      rw [← hi]
      exact chartSupportLift_image_inverse _ U hchart.1.injOn_support S hSU
    exact ⟨hQi,by dsimp only; rw [hs]; exact ⟨hSU,hNU,hchart.1.mono hNU,hST⟩⟩
  refine ⟨fun Q hQ => (hlift Q hQ).1,?_⟩
  intro S hS
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hS
  exact (hlift Q hQ).2

end
end TiltedIsing.Impl.RG

