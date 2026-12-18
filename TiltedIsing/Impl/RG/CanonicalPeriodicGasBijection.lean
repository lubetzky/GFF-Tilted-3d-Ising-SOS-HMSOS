-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicSummands

/-! # Connected periodic summands in component form

§4.1.1 [`sec:canonical-extension`]. These are the actual summand restrictions of the
periodic coefficient, rewritten for the component decomposition.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicGasBijectionSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicGasBijectionTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Compatible finite families, including the empty family, in the
one-step gas at Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def IsCompatibleDefectFamily (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : Prop :=
  (∀ D ∈ F, PeriodicSupportConnected D) ∧
    (F : Set (Finset (TransverseTorus n Θ₁ Θ₂))).Pairwise (fun D E => periodicMixedCompatible D E)

theorem id_disjoint_iff (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P Q : Finset (PeriodicTile n Θ₁ Θ₂))
    (_hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (_hQ : (Q : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    Disjoint (id P) (id Q) ↔ Disjoint P Q := Iff.rfl

/-- Collections of the connected defect decompositions in the source
bijection (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). The pattern attached to a block is its
actual enlarged-pattern union, not an additional choice. -/
def IsMixedDecoration (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) : Prop :=
  (∀ B ∈ C, Summand φ β hR (mixedFamilyPattern φ β hR B) B) ∧
    (C : Set (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))).Pairwise (fun B B' => Disjoint
      (id (mixedFamilyPattern φ β hR B))
      (id (mixedFamilyPattern φ β hR B')))

theorem mixedComponents_isMixedDecoration (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hF : IsCompatibleDefectFamily F) :
    IsMixedDecoration φ β hR (mixedComponents φ β hR F) := by
  refine ⟨?_,?_⟩
  · intro B hB
    obtain ⟨K,rfl⟩ := (mem_mixedComponents φ β hR F B).mp hB
    have hsub := mixedComponent_subset φ β hR F K
    refine ⟨mixedComponent_nonempty φ β hR F K,fun D hD => hF.1 D (hsub hD),?_,
      mixedComponent_connected φ β hR F K,rfl⟩
    exact fun D hD E hE hne => hF.2 (hsub hD) (hsub hE) hne
  · intro B hB B' hB' hne
    apply (id_disjoint_iff φ _ _
      (mixedFamilyPattern_subset_tiling φ β hR B)
      (mixedFamilyPattern_subset_tiling φ β hR B')).mpr
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨D,hD,heD⟩ := Finset.mem_biUnion.mp he
    obtain ⟨E,hE,heE⟩ := Finset.mem_biUnion.mp he'
    have hp := (mixedComponents_isOverlapPartition φ β hR F).2.2 hB hB' hne D hD E hE
    exact Finset.disjoint_left.mp hp.2 heD heE

theorem enlargedPattern_nonempty (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) {D : Finset (TransverseTorus n Θ₁ Θ₂)}
    (hD : PeriodicSupportConnected D) : (enlargement φ β hR D).Nonempty :=
  enlargement_nonempty φ β hR D hD.1

theorem IsMixedDecoration.isOverlapPartition (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))))
    (hC : IsMixedDecoration φ β hR C) :
    IsOverlapPartition φ β hR (C.biUnion id) C := by
  refine ⟨rfl,fun B hB => ⟨(hC.1 B hB).1,(hC.1 B hB).2.2.2.1⟩,?_⟩
  intro B hB B' hB' hne D hD E hE
  have hdis := (id_disjoint_iff φ _ _
    (mixedFamilyPattern_subset_tiling φ β hR B)
    (mixedFamilyPattern_subset_tiling φ β hR B')).mp (hC.2 hB hB' hne)
  have hDE : Disjoint (enlargement φ β hR D) (enlargement φ β hR E) := by
    exact hdis.mono
      (fun e he => Finset.mem_biUnion.mpr ⟨D,hD,he⟩)
      (fun e he => Finset.mem_biUnion.mpr ⟨E,hE,he⟩)
  refine ⟨?_,hDE⟩
  intro heq
  subst E
  obtain ⟨e,he⟩ := enlargedPattern_nonempty φ β hR ((hC.1 B hB).2.1 D hD)
  exact Finset.disjoint_left.mp hDE he he

theorem IsMixedDecoration.union_compatible (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))))
    (hC : IsMixedDecoration φ β hR C) :
    IsCompatibleDefectFamily (C.biUnion id) := by
  refine ⟨?_,?_⟩
  · intro D hD
    obtain ⟨B,hB,hDB⟩ := Finset.mem_biUnion.mp hD
    exact (hC.1 B hB).2.1 D hDB
  · intro D hD E hE hne
    obtain ⟨B,hB,hDB⟩ := Finset.mem_biUnion.mp hD
    obtain ⟨B',hB',hEB'⟩ := Finset.mem_biUnion.mp hE
    by_cases he : B = B'
    · subst B'
      exact (hC.1 B hB).2.2.1 hDB hEB' hne
    · exact disjoint_enlargements_compatible φ β hR D E
        ((hC.isOverlapPartition φ β hR C).2.2 hB hB' he D hDB E hEB').2

/-- The actual grouping and union maps are inverse bijections
(Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). This is the undecorated-by-pattern-index form of the
source bijection: each block carries exactly its union pattern. -/
def mixedComponentBijection (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) :
    {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) // IsCompatibleDefectFamily F} ≃
      {C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))) // IsMixedDecoration φ β hR C} where
  toFun F := ⟨mixedComponents φ β hR F.val,mixedComponents_isMixedDecoration φ β hR F.val F.property⟩
  invFun C := ⟨C.val.biUnion id,C.property.union_compatible φ β hR C.val⟩
  left_inv F := Subtype.ext (mixedComponents_union φ β hR F.val)
  right_inv C := Subtype.ext
    (overlapPartition_unique φ β hR (C.val.biUnion id) C.val
      (C.property.isOverlapPartition φ β hR C.val)).symm

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
