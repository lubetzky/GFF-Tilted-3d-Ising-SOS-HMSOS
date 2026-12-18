-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityWitnessLift
public import TiltedIsing.Impl.RG.PeriodicLocalityChartCandidateFamilies

/-! # Simultaneous actual enlargement transport

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Enlargement unions commute with the family projection.
Shared-lozenge overlap is reflected on a tile chart, rather than inferred
from adjacency of boundary triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance chartEnlargementsSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance chartEnlargementsSupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance chartEnlargementsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Projection commutes with the entire actual enlarged union of a
candidate family in a common footprint chart. -/
theorem chartFamilyProject_enlargedUnion {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : ι → Finset Square)
    (hN : ∀ j, EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood (D j))) :
    (Finset.univ.biUnion fun j => periodicEnlargedFootprint φ
      ((D j).image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
      (historyBudget β) (historyLength β) (historyRadius β) hR) =
    (Finset.univ.biUnion fun j => enlargedPattern (periodicSortingPlanarReference φ)
      β hR (D j)).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  classical
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro j _
  exact periodicEnlargedFootprint_eq_rotated_image φ (D j) (hN j) _ _ _ hR

/-- An injective tile chart reflects shared-lozenge intersection. -/
theorem image_inter_nonempty_iff_of_tileChart {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (f : α → γ) (T A B : Finset α) (hT : Set.InjOn f (T : Set α))
    (hA : A ⊆ T) (hB : B ⊆ T) :
    (A.image f ∩ B.image f).Nonempty ↔ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨b,hb,hf⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    have hab := hT (hA ha) (hB hb) (he.trans hf.symm)
    exact ⟨a,Finset.mem_inter.mpr ⟨ha,hab.symm ▸ hb⟩⟩
  · rintro ⟨a,ha⟩
    exact ⟨f a,Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨a,(Finset.mem_inter.mp ha).1,rfl⟩,
       Finset.mem_image.mpr ⟨a,(Finset.mem_inter.mp ha).2,rfl⟩⟩⟩

/-- The actual periodic enlarged-pattern overlap test is exactly the
planar shared-lozenge test once the two actual enlargements lie in one
tile chart. The premise names chart injectivity, not overlap preservation. -/
theorem periodicEnlarged_overlap_iff_of_tileChart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S U : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S))
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood U))
    (T : Finset (HexVertex × HexVertex))
    (hT : Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) (T : Set _))
    (hST : enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ T)
    (hUT : enlargedPattern (periodicSortingPlanarReference φ) β hR U ⊆ T) :
    (periodicEnlargedFootprint φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) (historyLength β)
      (historyRadius β) hR ∩
     periodicEnlargedFootprint φ (U.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) (historyLength β)
      (historyRadius β) hR).Nonempty ↔
    ¬ Disjoint (enlargedPattern (periodicSortingPlanarReference φ) β hR S)
      (enlargedPattern (periodicSortingPlanarReference φ) β hR U) := by
  rw [periodicEnlargedFootprint_eq_rotated_image φ S hS,
    periodicEnlargedFootprint_eq_rotated_image φ U hU]
  exact (image_inter_nonempty_iff_of_tileChart _ T _ _ hT hST hUT).trans
    Finset.not_disjoint_iff_nonempty_inter.symm

end
end TiltedIsing.Impl.RG

