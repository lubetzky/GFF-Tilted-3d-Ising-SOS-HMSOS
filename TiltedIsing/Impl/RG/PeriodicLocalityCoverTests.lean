-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalitySortingRotation
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarPhysicalActivity
public import TiltedIsing.Impl.Lozenge.GeometryMixedActivityDecay

/-! # Actual footprint size and good-mass tests in a common chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The same exact tile and support cardinalities preserve
the good/bad decision and hence the quantity q used in the thin/fat split.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance coverTestsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance coverTestsSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Each support column is among its radius-two footprint columns. -/
theorem support_subset_footprintStackNeighborhood (S : Finset Square) :
    S ⊆ footprintStackNeighborhood S := by
  classical
  intro x hx
  exact (mem_footprintStackNeighborhood_iff_offset S x).mpr
    ⟨x,hx,0,by simp [footprintOffsets,Finset.mem_Icc,Prod.le_def],by simp⟩

/-- The support size, as well as the footprint size, is unchanged in the
actual cover chart. -/
theorem chartSupport_image_card_of_footprintChart {n Θ₁ Θ₂ : ℕ+}
    (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) :
    (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))).card = S.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  exact hN (support_mem_nbhd1 _ (support_subset_footprintStackNeighborhood S hx))
    (support_mem_nbhd1 _ (support_subset_footprintStackNeighborhood S hy)) he

/-- The literal periodic bad-support inequality is the literal planar
bad-support inequality in the common chart, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicFootprintBad_image_iff_planar {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) (B : ℝ) :
    periodicFootprintBad φ B (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) ↔
      B * S.card ≤ (footprintStackPattern φ.sortSpin S).card := by
  unfold periodicFootprintBad
  rw [chartSupport_image_card_of_footprintChart S hN,
    periodicFootprintPattern_card_eq_planar φ S hN]

/-- Every member of a family has exactly the same good footprint mass.
The finite sum counts good footprints with their source multiplicities. -/
theorem periodicMixedGoodMass_image_eq_planar {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (D : ι → Finset Square)
    (hN : ∀ j, EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood (D j))) :
    periodicMixedGoodMass φ (fun j => (D j).image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) =
      ∑ j, mixedSupportGoodMass (periodicSortingPlanarReference φ) β (D j) := by
  unfold periodicMixedGoodMass
  apply Finset.sum_congr rfl
  intro j _
  rw [periodicFootprintPattern_card_eq_planar φ (D j) (hN j)]
  dsimp only [mixedSupportGoodMass,periodicSortingPlanarReference]
  rw [periodicFootprintBad_image_iff_planar φ (D j) (hN j)]
  by_cases hb : historyBudget β * (D j).card ≤ (footprintStackPattern φ.sortSpin (D j)).card
  · rw [if_pos hb,if_neg (not_lt.mpr hb)]
  · rw [if_neg hb,if_pos (lt_of_not_ge hb)]

/-- The actual good enlargement is the projection of the actual planar
good enlargement at the same scales, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicEnlargedFootprint_good_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) (B L R : ℝ) (hR : 2 ≤ R)
    (hg : ((footprintStackPattern φ.sortSpin S).card : ℝ) < B * S.card) :
    periodicEnlargedFootprint φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) B L R hR =
    (enlargedPatternAtScales (periodicSortingPlanarReference φ) B L R hR S).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  have hn : ¬ periodicFootprintBad φ B (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) := by
    rw [periodicFootprintBad_image_iff_planar φ S hN]
    exact not_le.mpr hg
  dsimp only [periodicSortingPlanarReference,enlargedPatternAtScales]
  rw [periodicEnlargedFootprint,if_neg hn,if_pos hg]
  exact periodicFootprintPattern_eq_rotated_image φ S hN

end
end TiltedIsing.Impl.RG

