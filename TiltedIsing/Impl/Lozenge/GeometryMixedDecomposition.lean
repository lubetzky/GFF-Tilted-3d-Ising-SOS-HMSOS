-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedComponents

/-!
# Uniqueness of overlap-component decompositions

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: the grouping and union maps are inverse because a
connected block cannot leave a component, and no overlap edge crosses blocks.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set SimpleGraph TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual union pattern of a finite family, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def mixedFamilyPattern (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square)) :
    Finset (HexVertex × HexVertex) := F.biUnion (enlargedPattern φ β hR)

/-- A partition into nonempty overlap-connected blocks with no cross
edge, exactly the components of Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def IsOverlapPartition (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square))
    (C : Finset (Finset (Finset Square))) : Prop :=
  C.biUnion id = F ∧
  (∀ B ∈ C, B.Nonempty ∧
    ((enlargedPatternOverlapGraph φ β hR).induce (B : Set _)).Connected) ∧
  (C : Set (Finset (Finset Square))).Pairwise (fun B B' => ∀ D ∈ B, ∀ E ∈ B',
    D ≠ E ∧ Disjoint (enlargedPattern φ β hR D) (enlargedPattern φ β hR E))

theorem mixedComponents_isOverlapPartition (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square)) :
    IsOverlapPartition φ β hR F (mixedComponents φ β hR F) := by
  refine ⟨mixedComponents_union φ β hR F,?_,?_⟩
  · intro B hB
    obtain ⟨C,rfl⟩ := (mem_mixedComponents φ β hR F B).mp hB
    exact ⟨mixedComponent_nonempty φ β hR F C,mixedComponent_connected φ β hR F C⟩
  · intro B hB B' hB' hne
    obtain ⟨C,rfl⟩ := (mem_mixedComponents φ β hR F B).mp hB
    obtain ⟨C',rfl⟩ := (mem_mixedComponents φ β hR F B').mp hB'
    intro D hD E hE
    exact mixedComponent_cross_disjoint φ β hR F C C' (fun h => hne (congrArg _ h)) D E hD hE

/-- A connected block in any no-cross-edge partition is precisely one
actual graph component, not an arbitrary grouping (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem overlapPartition_block_eq_component (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square))
    (C : Finset (Finset (Finset Square))) (hC : IsOverlapPartition φ β hR F C)
    (B : Finset (Finset Square)) (hB : B ∈ C) :
    ∃ K, mixedComponent φ β hR F K = B := by
  have hsub (B : Finset (Finset Square)) (hB : B ∈ C) : B ⊆ F := by
    rw [← hC.1]
    intro D hD
    exact Finset.mem_biUnion.mpr ⟨B,hB,hD⟩
  obtain ⟨D,hD⟩ := (hC.2.1 B hB).1
  let d : ↥F := ⟨D,hsub B hB hD⟩
  let G := (enlargedPatternOverlapGraph φ β hR).induce (F : Set _)
  refine ⟨G.connectedComponentMk d,?_⟩
  ext E
  rw [mem_mixedComponent]
  constructor
  · rintro ⟨hEF,hK⟩
    have hr : G.Reachable d ⟨E,hEF⟩ := ConnectedComponent.exact hK.symm
    rw [reachable_iff_reflTransGen] at hr
    have hc {a b : ↥F} (ha : a.val ∈ B) (hab : G.Adj a b) : b.val ∈ B := by
      have hbF := (Finset.ext_iff.mp hC.1 b.val).mpr b.property
      obtain ⟨B',hB',hb⟩ := Finset.mem_biUnion.mp hbF
      by_cases he : B = B'
      · exact he.symm ▸ hb
      · have hh := hC.2.2 hB hB' he a.val ha b.val hb
        exact False.elim (hab.2 hh.2)
    have hreach {a b : ↥F} (ha : a.val ∈ B) (hr : Relation.ReflTransGen G.Adj a b) :
        b.val ∈ B := by
      induction hr with
      | refl => exact ha
      | @tail b c hr hbc ih => exact hc ih hbc
    exact hreach hD hr
  · intro hEB
    refine ⟨hsub B hB hEB,?_⟩
    let f : ((enlargedPatternOverlapGraph φ β hR).induce (B : Set _)) →g G :=
      { toFun := fun a => ⟨a.val,hsub B hB a.property⟩
        map_rel' := by intro a b hab; exact hab }
    have hr := ((hC.2.1 B hB).2.preconnected ⟨E,hEB⟩ ⟨D,hD⟩).map f
    exact ConnectedComponent.sound hr

/-- The source's grouping is unique, including the empty family. -/
theorem overlapPartition_unique (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square))
    (C : Finset (Finset (Finset Square))) (hC : IsOverlapPartition φ β hR F C) :
    C = mixedComponents φ β hR F := by
  apply Finset.Subset.antisymm
  · intro B hB
    exact (mem_mixedComponents φ β hR F B).mpr
      (overlapPartition_block_eq_component φ β hR F C hC B hB)
  · intro B hB
    obtain ⟨K,rfl⟩ := (mem_mixedComponents φ β hR F B).mp hB
    obtain ⟨D,hD⟩ := mixedComponent_nonempty φ β hR F K
    have hDF := mixedComponent_subset φ β hR F K hD
    rw [← hC.1] at hDF
    obtain ⟨B',hB',hDB'⟩ := Finset.mem_biUnion.mp hDF
    obtain ⟨K',hK'⟩ := overlapPartition_block_eq_component φ β hR F C hC B' hB'
    have hDK := ((mem_mixedComponent φ β hR F K D).mp hD).choose_spec
    have hDK' := ((mem_mixedComponent φ β hR F K' D).mp (hK'.symm ▸ hDB')).choose_spec
    have hKK' : K = K' := hDK.symm.trans hDK'
    simpa only [hKK', hK'] using hB'

/-- Products factor exactly over the unique overlap components,
without any convergence assumption (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem overlapPartition_weight (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset Square))
    (C : Finset (Finset (Finset Square))) (hC : IsOverlapPartition φ β hR F C) :
    (∏ D ∈ F, hmsosDefectActivity φ β D) =
      ∏ B ∈ C, ∏ D ∈ B, hmsosDefectActivity φ β D := by
  rw [← hC.1]
  apply Finset.prod_biUnion
  intro B hB B' hB' hne
  apply Finset.disjoint_left.mpr
  intro D hD hD'
  exact (hC.2.2 hB hB' hne D hD D hD').1 rfl

end
end TiltedIsing.Impl.Lozenge
