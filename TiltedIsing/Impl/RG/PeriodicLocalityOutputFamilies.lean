-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCandidateProjection

/-! # Family overlap and exact output unions in one actual chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: shared lozenges, the connected overlap graph and the
exact enlarged union are preserved by the common candidate projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos SimpleGraph
noncomputable section
local instance outputFamilyQuotientEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _
local instance outputFamilySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance outputFamilySupportEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance outputFamilyTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Projection is a bijection on the members of a finite chart family. -/
def chartFamilyMemberEquiv {n Θ₁ Θ₂ : ℕ+} (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U) :
    F ≃ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F :=
  Equiv.ofBijective (fun S => ⟨S.val.image (QuotientAddGroup.mk
    (s := transverseLattice n Θ₁ Θ₂)),
    (mem_chartFamilyProject _ F _).mpr ⟨S.val,S.property,rfl⟩⟩) (by
      constructor
      · intro S T he
        apply Subtype.ext
        exact chartSupport_image_injective _ U hU.injOn_support
          (hF S.val S.property) (hF T.val T.property) (congrArg Subtype.val he)
      · intro D
        obtain ⟨S,hS,he⟩ := (mem_chartFamilyProject _ F D.val).mp D.property
        exact ⟨⟨S,hS⟩,Subtype.ext he⟩)

/-- The entire shared-lozenge overlap graph is preserved, including the
requirement that its two endpoints be distinct family members. -/
def chartFamilyOverlapIso {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (U : Finset Square) (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (T : Finset (HexVertex × HexVertex))
    (hT : Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) (T : Set _))
    (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U)
    (hN : ∀ S ∈ F, EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S))
    (hST : ∀ S ∈ F, enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆ T) :
    ((enlargedPatternOverlapGraph (periodicSortingPlanarReference φ) β hR).induce
      (F : Set (Finset Square))) ≃g
      periodicMixedOverlapGraph φ (historyBudget β) (historyLength β) (historyRadius β)
        hR (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F) where
  toEquiv := chartFamilyMemberEquiv U hU F hF
  map_rel_iff' := by
    intro S V
    have he : (chartFamilyMemberEquiv U hU F hF S ≠
        chartFamilyMemberEquiv U hU F hF V) ↔ S.val ≠ V.val := by
      rw [(chartFamilyMemberEquiv U hU F hF).injective.ne_iff,Subtype.val_injective.ne_iff]
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr he
    exact periodicEnlarged_overlap_iff_of_tileChart φ β hR
      S.val V.val (hN S.val S.property) (hN V.val V.property) T hT
        (hST S.val S.property) (hST V.val V.property)

/-- The actual enlarged union commutes with finite family projection. -/
theorem chartFamily_enlarged_biUnion {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset Square))
    (hN : ∀ S ∈ F, EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood S)) :
    (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F).biUnion
      (fun D => periodicEnlargedFootprint φ D (historyBudget β) (historyLength β)
        (historyRadius β) hR) =
      (F.biUnion (enlargedPattern (periodicSortingPlanarReference φ) β hR)).image
        (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨Q,hQ,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨S,hS,rfl⟩ := (mem_chartFamilyProject _ F Q).mp hQ
    change t ∈ periodicEnlargedFootprint φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) (historyLength β)
      (historyRadius β) hR at ht
    rw [periodicEnlargedFootprint_eq_rotated_image φ S (hN S hS)] at ht
    obtain ⟨e,he,het⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr ⟨S,hS,he⟩,het⟩
  · intro ht
    obtain ⟨e,he,het⟩ := Finset.mem_image.mp ht
    obtain ⟨S,hS,he⟩ := Finset.mem_biUnion.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨_,(mem_chartFamilyProject _ F _).mpr ⟨S,hS,rfl⟩,?_⟩
    change t ∈ periodicEnlargedFootprint φ (S.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂))) (historyBudget β) (historyLength β)
      (historyRadius β) hR
    rw [periodicEnlargedFootprint_eq_rotated_image φ S (hN S hS)]
    exact Finset.mem_image.mpr ⟨e,he,het⟩

end
end TiltedIsing.Impl.RG

