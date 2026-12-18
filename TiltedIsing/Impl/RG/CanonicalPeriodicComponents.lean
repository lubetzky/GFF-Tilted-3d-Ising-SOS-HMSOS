-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPhysicalMatching

/-! # Actual overlap components of the periodic constrained gas

§4.1.1 [`sec:canonical-extension`]. Components are taken in the graph of the actual
periodic enlarged footprints. They include noncontractible supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set SimpleGraph
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance siteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance tileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual enlargement at the fixed source witness scales. -/
def enlargement (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  periodicEnlargedFootprint φ D (historyBudget β) (historyLength β) (historyRadius β) hR

/-- The overlap graph on all quotient supports, before restricting to a
particular gas family. Its edges mean an actual common enlarged tile. -/
def overlapGraph (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) : SimpleGraph (Finset (TransverseTorus n Θ₁ Θ₂)) where
  Adj D E := D ≠ E ∧ ¬ Disjoint (enlargement φ β hR D) (enlargement φ β hR E)
  symm := ⟨by intro D E h; exact ⟨h.1.symm,fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨by intro D h; exact h.1 rfl⟩

/-- One actual connected component of the overlap graph on F,
returned on the original support carrier (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponent (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    Finset (Finset (TransverseTorus n Θ₁ Θ₂)) :=
  C.supp.toFinite.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_mixedComponent (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    D ∈ mixedComponent φ β hR F C ↔ ∃ hD : D ∈ F,
      ((overlapGraph φ β hR).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩ = C := by
  simp only [mixedComponent, Finset.mem_map, Set.Finite.mem_toFinset,
    ConnectedComponent.mem_supp_iff, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨D,hD⟩,hC,rfl⟩
    exact ⟨hD,hC⟩
  · rintro ⟨hD,hC⟩
    exact ⟨⟨D,hD⟩,hC,rfl⟩

/-- The canonical finite set of components (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponents (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :=
  (Set.finite_range (mixedComponent φ β hR F)).toFinset

@[simp] theorem mem_mixedComponents (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (B : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    B ∈ mixedComponents φ β hR F ↔ ∃ C, mixedComponent φ β hR F C = B := by
  simp [mixedComponents]

theorem mixedComponent_nonempty (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    (mixedComponent φ β hR F C).Nonempty := by
  obtain ⟨D,hD⟩ := C.nonempty_supp
  exact ⟨D.val,(mem_mixedComponent φ β hR F C D.val).mpr
    ⟨D.property,(C.mem_supp_iff D).mp hD⟩⟩

theorem mixedComponent_subset (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    mixedComponent φ β hR F C ⊆ F := by
  intro D hD
  exact ((mem_mixedComponent φ β hR F C D).mp hD).choose

/-- The components cover every defect exactly (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponents_union (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    (mixedComponents φ β hR F).biUnion id = F := by
  ext D
  simp only [Finset.mem_biUnion, mem_mixedComponents, id_eq]
  constructor
  · rintro ⟨B,⟨C,rfl⟩,hD⟩
    exact mixedComponent_subset φ β hR F C hD
  · intro hD
    let C := ((overlapGraph φ β hR).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩
    exact ⟨mixedComponent φ β hR F C,⟨C,rfl⟩,
      (mem_mixedComponent φ β hR F C D).mpr ⟨hD,rfl⟩⟩

/-- Each returned family is connected in the actual overlap graph. -/
theorem mixedComponent_connected (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    ((overlapGraph φ β hR).induce
      (mixedComponent φ β hR F C : Set _)).Connected := by
  let e : C ≃ ↥(mixedComponent φ β hR F C) :=
    { toFun := fun D => ⟨D.val.val,(mem_mixedComponent φ β hR F C D.val.val).mpr
          ⟨D.val.property,(C.mem_supp_iff D.val).mp D.property⟩⟩
      invFun := fun D => ⟨⟨D.val,mixedComponent_subset φ β hR F C D.property⟩,
        (C.mem_supp_iff _).mpr ((mem_mixedComponent φ β hR F C D.val).mp D.property).choose_spec⟩
      left_inv := by intro D; rfl
      right_inv := by intro D; rfl }
  let g : C.toSimpleGraph ≃g ((overlapGraph φ β hR).induce
      (mixedComponent φ β hR F C : Set _)) :=
    { toEquiv := e
      map_rel_iff' := by intro D E; rfl }
  exact g.connected_iff.mp C.connected_toSimpleGraph

/-- Different components have disjoint enlarged-pattern unions,
as well as disjoint support families (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponent_cross_disjoint (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C C' : ((overlapGraph φ β hR).induce (F : Set _)).ConnectedComponent)
    (hne : C ≠ C') (D E : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ mixedComponent φ β hR F C) (hE : E ∈ mixedComponent φ β hR F C') :
    D ≠ E ∧ Disjoint (enlargement φ β hR D) (enlargement φ β hR E) := by
  obtain ⟨hDF,hDC⟩ := (mem_mixedComponent φ β hR F C D).mp hD
  obtain ⟨hEF,hEC⟩ := (mem_mixedComponent φ β hR F C' E).mp hE
  have hDE : D ≠ E := by
    intro h
    subst E
    exact hne (hDC.symm.trans hEC)
  refine ⟨hDE,?_⟩
  by_contra hd
  have ha : ((overlapGraph φ β hR).induce (F : Set _)).Adj
      ⟨D,hDF⟩ ⟨E,hEF⟩ := ⟨hDE,hd⟩
  have he := ConnectedComponent.connectedComponentMk_eq_of_adj ha
  exact hne (hDC.symm.trans (he.trans hEC))

/-- The actual union pattern of a finite family, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def mixedFamilyPattern (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    Finset (PeriodicTile n Θ₁ Θ₂) := F.biUnion (enlargement φ β hR)

/-- A partition into nonempty overlap-connected blocks with no cross
edge, exactly the components of Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def IsOverlapPartition (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) : Prop :=
  C.biUnion id = F ∧
  (∀ B ∈ C, B.Nonempty ∧
    ((overlapGraph φ β hR).induce (B : Set _)).Connected) ∧
  (C : Set (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))).Pairwise (fun B B' => ∀ D ∈ B, ∀ E ∈ B',
    D ≠ E ∧ Disjoint (enlargement φ β hR D) (enlargement φ β hR E))

theorem mixedComponents_isOverlapPartition (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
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
theorem overlapPartition_block_eq_component (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) (hC : IsOverlapPartition φ β hR F C)
    (B : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) (hB : B ∈ C) :
    ∃ K, mixedComponent φ β hR F K = B := by
  have hsub (B : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) (hB : B ∈ C) : B ⊆ F := by
    rw [← hC.1]
    intro D hD
    exact Finset.mem_biUnion.mpr ⟨B,hB,hD⟩
  obtain ⟨D,hD⟩ := (hC.2.1 B hB).1
  let d : ↥F := ⟨D,hsub B hB hD⟩
  let G := (overlapGraph φ β hR).induce (F : Set _)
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
    let f : ((overlapGraph φ β hR).induce (B : Set _)) →g G :=
      { toFun := fun a => ⟨a.val,hsub B hB a.property⟩
        map_rel' := by intro a b hab; exact hab }
    have hr := ((hC.2.1 B hB).2.preconnected ⟨E,hEB⟩ ⟨D,hD⟩).map f
    exact ConnectedComponent.sound hr

/-- The source's grouping is unique, including the empty family. -/
theorem overlapPartition_unique (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) (hC : IsOverlapPartition φ β hR F C) :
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
theorem overlapPartition_weight (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (C : Finset (Finset (Finset (TransverseTorus n Θ₁ Θ₂)))) (hC : IsOverlapPartition φ β hR F C) :
    (∏ D ∈ F, periodicHmsosDefectActivity φ β D) =
      ∏ B ∈ C, ∏ D ∈ B, periodicHmsosDefectActivity φ β D := by
  rw [← hC.1]
  apply Finset.prod_biUnion
  intro B hB B' hB' hne
  apply Finset.disjoint_left.mpr
  intro D hD hD'
  exact (hC.2.2 hB hB' hne D hD D hD').1 rfl

/-- The source periodic overlap graph is exactly the induced graph used
for component grouping, including all identified period crossings. -/
theorem periodicOverlapGraph_eq (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    periodicMixedOverlapGraph φ (historyBudget β) (historyLength β) (historyRadius β) hR F =
      (overlapGraph φ β hR).induce (F : Set _) := by
  ext D E
  simp only [periodicMixedOverlapGraph,SimpleGraph.induce_adj,
    SimpleGraph.comap_adj,overlapGraph,enlargement,Subtype.coe_ne_coe]
  constructor
  · rintro ⟨hne,x,hx⟩
    exact ⟨fun h => hne (Subtype.ext h),Finset.not_disjoint_iff.mpr
      ⟨x,(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩⟩
  · rintro ⟨hne,hd⟩
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨fun h => hne (congrArg Subtype.val h),x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
