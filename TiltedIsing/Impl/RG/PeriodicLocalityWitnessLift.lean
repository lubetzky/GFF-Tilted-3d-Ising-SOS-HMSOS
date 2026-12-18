-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityRotatedTubes
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarWitnessRows
public import TiltedIsing.Impl.RG.PeriodicLocalityCoverTests

/-! # Equality of the actual periodic and lifted planar witnesses

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The proof compares the actual footprint and active
complete-wall tubes. Inactive quotient rows contribute no tube. Physical
period changes of representatives and sorting rotation are both included.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance witnessLiftSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance witnessLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The existing periodic deterministic footprint witness is exactly the
projected sorting rotation of the existing planar deterministic witness.
Only the original footprint neighborhood must embed; radius-R cores may wrap.
This is the actual bad-enlargement comparison in the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem periodicFootprintWitness_eq_rotated_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) (L R : ℝ) (hR : 2 ≤ R) :
    periodicFootprintWitness φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) L R hR =
    (footprintStackWitness φ.sortSpin φ.sortSpin_monotone
      (periodicSortingPlanarReference φ).ends S L R hR).image
        (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  classical
  ext t
  constructor
  · intro ht
    rcases (mem_periodicFootprintWitness_iff_liftedWallTube φ S hN L R hR t).mp ht with
        ht | ⟨x,hx,d,ha,hl,ht⟩
    · rw [periodicFootprintPattern_eq_rotated_image φ S hN] at ht
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨e,
        (mem_footprintStackWitness_iff_wallTube _ _ _ S L R hR e).mpr (Or.inl he),rfl⟩
    · obtain ⟨a,ha',rfl⟩ := ht
      have hasurf : a ∈ surfacePlaquetteImage φ.spin := ha'.1
      rw [surfacePlaquetteImage_sortingRotate φ] at hasurf
      obtain ⟨e,he,rfl⟩ := hasurf
      refine Finset.mem_image.mpr ⟨e,?_,rfl⟩
      apply (mem_footprintStackWitness_iff_wallTube _ _ _ S L R hR e).mpr
      refine Or.inr ⟨x,hx,d,ha,?_,?_⟩
      · rwa [footprintStackRow_length_eq_physical]
      · exact (footprintStackRow_straightTube_rotated φ x d R e).mp ha'
  · intro ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    apply (mem_periodicFootprintWitness_iff_liftedWallTube φ S hN L R hR _).mpr
    rcases (mem_footprintStackWitness_iff_wallTube _ _ _ S L R hR e).mp he with
        he | ⟨x,hx,d,ha,hl,he⟩
    · apply Or.inl
      rw [periodicFootprintPattern_eq_rotated_image φ S hN]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    · refine Or.inr ⟨x,hx,d,ha,?_,sortingRotateEdge e,?_,rfl⟩
      · rwa [← footprintStackRow_length_eq_physical φ x d]
      · exact (footprintStackRow_straightTube_rotated φ x d R e).mpr he

/-- Both actual branches of the enlargement construction commute with the
finite lift, at arbitrary scales and without a large-period assumption.
The neighborhood chart is an internal ingredient still to be supplied
from the source diameter bound. -/
theorem periodicEnlargedFootprint_eq_rotated_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) (B L R : ℝ) (hR : 2 ≤ R) :
    periodicEnlargedFootprint φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) B L R hR =
    (enlargedPatternAtScales (periodicSortingPlanarReference φ) B L R hR S).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  classical
  by_cases hg : ((footprintStackPattern φ.sortSpin S).card : ℝ) < B * S.card
  · exact periodicEnlargedFootprint_good_image φ S hN B L R hR hg
  · have hb := (periodicFootprintBad_image_iff_planar φ S hN B).mpr (le_of_not_gt hg)
    dsimp only [enlargedPatternAtScales,periodicSortingPlanarReference]
    rw [periodicEnlargedFootprint,if_pos hb,if_neg hg]
    exact periodicFootprintWitness_eq_rotated_image φ S hN L R hR

end
end TiltedIsing.Impl.RG

