-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicPatternDecoration

/-! # Periodic pattern-gas regrouping

§4.1.1 [`sec:canonical-extension`]: retain the actual constrained periodic HMSOS activities
and the unique connected components of their enlarged-footprint graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicGasEquivalenceSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicGasEquivalenceTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Restricted compatible defect families in the source gas. -/
abbrev AvailableDefectFamily (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) // IsCompatibleDefectFamily F ∧ ∀ D ∈ F, D ∈ A}

/-- Restricted collections of connected component summands. -/
abbrev AvailableMixedDecoration (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  {C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))) // IsMixedDecoration φ β hR C ∧
    ∀ B ∈ C, ∀ D ∈ B, D ∈ A}

/-- Availability commutes with component grouping because neither
map adds or removes any defect (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def availableComponentEquiv (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :
    AvailableDefectFamily A ≃ AvailableMixedDecoration φ β hR A where
  toFun F := ⟨mixedComponents φ β hR F.val,
    mixedComponents_isMixedDecoration φ β hR F.val F.property.1,by
      intro B hB D hD
      obtain ⟨K,rfl⟩ := (mem_mixedComponents φ β hR F.val B).mp hB
      exact F.property.2 D (mixedComponent_subset φ β hR F.val K hD)⟩
  invFun C := ⟨C.val.biUnion id,C.property.1.union_compatible φ β hR C.val,by
    intro D hD
    obtain ⟨B,hB,hD⟩ := Finset.mem_biUnion.mp hD
    exact C.property.2 B hB D hD⟩
  left_inv F := Subtype.ext (mixedComponents_union φ β hR F.val)
  right_inv C := Subtype.ext
    (overlapPartition_unique φ β hR (C.val.biUnion id) C.val
      (C.property.1.isOverlapPartition φ β hR C.val)).symm

/-- Reindex actual blocks by their union patterns; the inverse is
literally the finite set of the chosen coefficient summands. -/
def patternDecorationEquiv (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :
    MixedPatternDecoration φ β hR A ≃ AvailableMixedDecoration φ β hR A :=
  Equiv.ofBijective
    (fun d => ⟨patternDecorationBlocks φ β hR A d,patternDecorationBlocks_spec φ β hR A d⟩)
    ⟨by
      intro d d' h
      exact patternDecorationBlocks_injective φ β hR A (congrArg Subtype.val h),by
      intro C
      obtain ⟨d,hd⟩ := patternDecorationBlocks_surjective φ β hR A C.val C.property.1 C.property.2
      exact ⟨d,Subtype.ext hd⟩⟩

/-- The source's component bijection, now indexed by its actual patterns. -/
def mixedGasEquiv (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) :
    AvailableDefectFamily A ≃ MixedPatternDecoration φ β hR A :=
  (availableComponentEquiv φ β hR A).trans (patternDecorationEquiv φ β hR A).symm

theorem mixedGasEquiv_blocks (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) (F : AvailableDefectFamily A) :
    patternDecorationBlocks φ β hR A (mixedGasEquiv φ β hR A F) = mixedComponents φ β hR F.val := by
  exact congrArg Subtype.val ((patternDecorationEquiv φ β hR A).apply_symm_apply
    (availableComponentEquiv φ β hR A F))

theorem patternDecoration_weight (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂)))
    (d : MixedPatternDecoration φ β hR A) :
    (∏ B ∈ patternDecorationBlocks φ β hR A d, ∏ D ∈ B, periodicHmsosDefectActivity φ β D) =
      ∏ P : ↥d.1.val, ∏ D ∈ (d.2 P).val, periodicHmsosDefectActivity φ β D := by
  unfold patternDecorationBlocks
  rw [Finset.prod_image (f := fun B : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) =>
    ∏ D ∈ B, periodicHmsosDefectActivity φ β D)]
  · rfl
  · intro P hP Q hQ he
    apply Subtype.ext
    have hi := congrArg (mixedFamilyPattern φ β hR) he
    simpa only [patternDecoration_familyPattern] using hi

/-- Products are preserved by the component bijection, including the
empty-family contribution 1 (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedGasEquiv_weight (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset (TransverseTorus n Θ₁ Θ₂))) (F : AvailableDefectFamily A) :
    (∏ D ∈ F.val, periodicHmsosDefectActivity φ β D) =
      ∏ P : ↥(mixedGasEquiv φ β hR A F).1.val,
        ∏ D ∈ ((mixedGasEquiv φ β hR A F).2 P).val, periodicHmsosDefectActivity φ β D := by
  rw [← patternDecoration_weight, mixedGasEquiv_blocks]
  exact overlapPartition_weight φ β hR F.val (mixedComponents φ β hR F.val)
    (mixedComponents_isOverlapPartition φ β hR F.val)

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
