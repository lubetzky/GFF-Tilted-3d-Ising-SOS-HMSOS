-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedDecomposition

/-!
# The component bijection for the mixed gas

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: compatible defect families correspond to connected
summand families whose union patterns have disjoint triangle supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set SimpleGraph TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Compatible finite families, including the empty family, in the
one-step gas at Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def IsCompatibleDefectFamily (F : Finset (Finset Square)) : Prop :=
  (∀ D ∈ F, IsPlanarDefectSupport D) ∧
    (F : Set (Finset Square)).Pairwise (fun D E => ¬ footprintIncompatible D E)

theorem mixedFamilyPattern_subset_tiling (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square)) :
    (mixedFamilyPattern φ β hR F : Set _) ⊆ φ.tiling := by
  intro e he
  obtain ⟨D,hD,he⟩ := Finset.mem_biUnion.mp he
  exact enlargedPatternAtScales_subset_tiling φ _ _ _ hR D he

/-- In one matching, sharing a triangle is exactly sharing its unique
tile; edge/vertex contact in the geometric plane remains allowed. -/
theorem triangleSupport_disjoint_iff (φ : PlanarFootprintReference)
    (P Q : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling) (hQ : (Q : Set _) ⊆ φ.tiling) :
    Disjoint (triangleSupport P) (triangleSupport Q) ↔ Disjoint P Q := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro e heP heQ
    exact Finset.disjoint_left.mp h
      ((mem_triangleSupport_iff P e.1).mpr ⟨e,heP,Or.inl rfl⟩)
      ((mem_triangleSupport_iff Q e.1).mpr ⟨e,heQ,Or.inl rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    obtain ⟨e,heP,hve⟩ := (mem_triangleSupport_iff P v).mp hvP
    obtain ⟨f,hfQ,hvf⟩ := (mem_triangleSupport_iff Q v).mp hvQ
    obtain ⟨g,hg,hu⟩ := φ.isPerfectMatching.2 v
    have hef : e = f := (hu e ⟨hP heP,hve⟩).trans (hu f ⟨hQ hfQ,hvf⟩).symm
    exact Finset.disjoint_left.mp h heP (hef.symm ▸ hfQ)

/-- Collections of the connected defect decompositions in the source
bijection (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). The pattern attached to a block is its
actual enlarged-pattern union, not an additional choice. -/
def IsMixedDecoration (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset Square))) : Prop :=
  (∀ B ∈ C, IsPlanarMixedSummand φ β hR (mixedFamilyPattern φ β hR B) B) ∧
    (C : Set (Finset (Finset Square))).Pairwise (fun B B' => Disjoint
      (triangleSupport (mixedFamilyPattern φ β hR B))
      (triangleSupport (mixedFamilyPattern φ β hR B')))

theorem mixedComponents_isMixedDecoration (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square))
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
    apply (triangleSupport_disjoint_iff φ _ _
      (mixedFamilyPattern_subset_tiling φ β hR B)
      (mixedFamilyPattern_subset_tiling φ β hR B')).mpr
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨D,hD,heD⟩ := Finset.mem_biUnion.mp he
    obtain ⟨E,hE,heE⟩ := Finset.mem_biUnion.mp he'
    have hp := (mixedComponents_isOverlapPartition φ β hR F).2.2 hB hB' hne D hD E hE
    exact Finset.disjoint_left.mp hp.2 heD heE

theorem enlargedPattern_nonempty (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) {D : Finset Square} (hD : IsPlanarDefectSupport D) :
    (enlargedPattern φ β hR D).Nonempty := by
  obtain ⟨x,hx⟩ := hD.1
  exact ⟨planarFootprintDot φ.spin x,
    footprintStackPattern_subset_enlargedPatternAtScales φ _ _ _ hR D
      (planarFootprintDot_mem φ.spin D (footprintStack_support_mem_neighborhood D hx))⟩

theorem IsMixedDecoration.isOverlapPartition (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset Square)))
    (hC : IsMixedDecoration φ β hR C) :
    IsOverlapPartition φ β hR (C.biUnion id) C := by
  refine ⟨rfl,fun B hB => ⟨(hC.1 B hB).1,(hC.1 B hB).2.2.2.1⟩,?_⟩
  intro B hB B' hB' hne D hD E hE
  have hdis := (triangleSupport_disjoint_iff φ _ _
    (mixedFamilyPattern_subset_tiling φ β hR B)
    (mixedFamilyPattern_subset_tiling φ β hR B')).mp (hC.2 hB hB' hne)
  have hDE : Disjoint (enlargedPattern φ β hR D) (enlargedPattern φ β hR E) := by
    exact hdis.mono
      (fun e he => Finset.mem_biUnion.mpr ⟨D,hD,he⟩)
      (fun e he => Finset.mem_biUnion.mpr ⟨E,hE,he⟩)
  refine ⟨?_,hDE⟩
  intro heq
  subst E
  obtain ⟨e,he⟩ := enlargedPattern_nonempty φ β hR ((hC.1 B hB).2.1 D hD)
  exact Finset.disjoint_left.mp hDE he he

theorem IsMixedDecoration.union_compatible (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (C : Finset (Finset (Finset Square)))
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
def mixedComponentBijection (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) :
    {F : Finset (Finset Square) // IsCompatibleDefectFamily F} ≃
      {C : Finset (Finset (Finset Square)) // IsMixedDecoration φ β hR C} where
  toFun F := ⟨mixedComponents φ β hR F.val,mixedComponents_isMixedDecoration φ β hR F.val F.property⟩
  invFun C := ⟨C.val.biUnion id,C.property.union_compatible φ β hR C.val⟩
  left_inv F := Subtype.ext (mixedComponents_union φ β hR F.val)
  right_inv C := Subtype.ext
    (overlapPartition_unique φ β hR (C.val.biUnion id) C.val
      (C.property.isOverlapPartition φ β hR C.val)).symm

end
end TiltedIsing.Impl.Lozenge
