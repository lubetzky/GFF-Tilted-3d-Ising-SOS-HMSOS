-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesIsolation

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open Set SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α δ : Type*} [DecidableEq α] [DecidableEq δ]

/-- Overlap of two selected component patterns, the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]. -/
def overlapGraph (Q : α → Finset δ) : SimpleGraph α where
  Adj a b := a ≠ b ∧ ¬ Disjoint (Q a) (Q b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [disjoint_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- One actual connected component of the overlap graph on F,
returned on the original support carrier (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponent (Q : α → Finset δ) (F : Finset α)
    (C : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent) :
    Finset α :=
  C.supp.toFinite.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_mixedComponent (Q : α → Finset δ) (F : Finset α)
    (C : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent)
    (D : α) :
    D ∈ mixedComponent Q F C ↔ ∃ hD : D ∈ F,
      ((overlapGraph Q).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩ = C := by
  simp only [mixedComponent, Finset.mem_map, Set.Finite.mem_toFinset,
    ConnectedComponent.mem_supp_iff, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨D,hD⟩,hC,rfl⟩
    exact ⟨hD,hC⟩
  · rintro ⟨hD,hC⟩
    exact ⟨⟨D,hD⟩,hC,rfl⟩

/-- The canonical finite set of components (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponents (Q : α → Finset δ) (F : Finset α) :
    Finset (Finset α) :=
  (Set.finite_range (mixedComponent Q F)).toFinset

@[simp] theorem mem_mixedComponents (Q : α → Finset δ) (F : Finset α)
    (B : Finset α) :
    B ∈ mixedComponents Q F ↔ ∃ C, mixedComponent Q F C = B := by
  simp [mixedComponents]

theorem mixedComponent_nonempty (Q : α → Finset δ) (F : Finset α)
    (C : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent) :
    (mixedComponent Q F C).Nonempty := by
  obtain ⟨D,hD⟩ := C.nonempty_supp
  exact ⟨D.val,(mem_mixedComponent Q F C D.val).mpr
    ⟨D.property,(C.mem_supp_iff D).mp hD⟩⟩

theorem mixedComponent_subset (Q : α → Finset δ) (F : Finset α)
    (C : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent) :
    mixedComponent Q F C ⊆ F := by
  intro D hD
  exact ((mem_mixedComponent Q F C D).mp hD).choose

/-- The components cover every defect exactly (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponents_union (Q : α → Finset δ) (F : Finset α) :
    (mixedComponents Q F).biUnion id = F := by
  ext D
  simp only [Finset.mem_biUnion, mem_mixedComponents, id_eq]
  constructor
  · rintro ⟨B,⟨C,rfl⟩,hD⟩
    exact mixedComponent_subset Q F C hD
  · intro hD
    let C := ((overlapGraph Q).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩
    exact ⟨mixedComponent Q F C,⟨C,rfl⟩,
      (mem_mixedComponent Q F C D).mpr ⟨hD,rfl⟩⟩

/-- Each returned family is connected in the actual overlap graph. -/
theorem mixedComponent_connected (Q : α → Finset δ) (F : Finset α)
    (C : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent) :
    ((overlapGraph Q).induce
      (mixedComponent Q F C : Set _)).Connected := by
  let e : C ≃ ↥(mixedComponent Q F C) :=
    { toFun := fun D => ⟨D.val.val,(mem_mixedComponent Q F C D.val.val).mpr
          ⟨D.val.property,(C.mem_supp_iff D.val).mp D.property⟩⟩
      invFun := fun D => ⟨⟨D.val,mixedComponent_subset Q F C D.property⟩,
        (C.mem_supp_iff _).mpr ((mem_mixedComponent Q F C D.val).mp D.property).choose_spec⟩
      left_inv := by intro D; rfl
      right_inv := by intro D; rfl }
  let g : C.toSimpleGraph ≃g ((overlapGraph Q).induce
      (mixedComponent Q F C : Set _)) :=
    { toEquiv := e
      map_rel_iff' := by intro D E; rfl }
  exact g.connected_iff.mp C.connected_toSimpleGraph

/-- Different components have disjoint enlarged-pattern unions,
as well as disjoint support families (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponent_cross_disjoint (Q : α → Finset δ) (F : Finset α)
    (C C' : ((overlapGraph Q).induce (F : Set _)).ConnectedComponent)
    (hne : C ≠ C') (D E : α)
    (hD : D ∈ mixedComponent Q F C) (hE : E ∈ mixedComponent Q F C') :
    D ≠ E ∧ Disjoint (Q D) (Q E) := by
  obtain ⟨hDF,hDC⟩ := (mem_mixedComponent Q F C D).mp hD
  obtain ⟨hEF,hEC⟩ := (mem_mixedComponent Q F C' E).mp hE
  have hDE : D ≠ E := by
    intro h
    subst E
    exact hne (hDC.symm.trans hEC)
  refine ⟨hDE,?_⟩
  by_contra hd
  have ha : ((overlapGraph Q).induce (F : Set _)).Adj
      ⟨D,hDF⟩ ⟨E,hEF⟩ := ⟨hDE,hd⟩
  have he := ConnectedComponent.connectedComponentMk_eq_of_adj ha
  exact hne (hDC.symm.trans (he.trans hEC))

/-- The actual union pattern of a finite family, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def mixedFamilyPattern (Q : α → Finset δ) (F : Finset α) :
    Finset δ := F.biUnion (Q)

/-- A partition into nonempty overlap-connected blocks with no cross
edge, exactly the components of Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def IsOverlapPartition (Q : α → Finset δ) (F : Finset α)
    (C : Finset (Finset α)) : Prop :=
  C.biUnion id = F ∧
  (∀ B ∈ C, B.Nonempty ∧
    ((overlapGraph Q).induce (B : Set _)).Connected) ∧
  (C : Set (Finset α)).Pairwise (fun B B' => ∀ D ∈ B, ∀ E ∈ B',
    D ≠ E ∧ Disjoint (Q D) (Q E))

theorem mixedComponents_isOverlapPartition (Q : α → Finset δ) (F : Finset α) :
    IsOverlapPartition Q F (mixedComponents Q F) := by
  refine ⟨mixedComponents_union Q F,?_,?_⟩
  · intro B hB
    obtain ⟨C,rfl⟩ := (mem_mixedComponents Q F B).mp hB
    exact ⟨mixedComponent_nonempty Q F C,mixedComponent_connected Q F C⟩
  · intro B hB B' hB' hne
    obtain ⟨C,rfl⟩ := (mem_mixedComponents Q F B).mp hB
    obtain ⟨C',rfl⟩ := (mem_mixedComponents Q F B').mp hB'
    intro D hD E hE
    exact mixedComponent_cross_disjoint Q F C C' (fun h => hne (congrArg _ h)) D E hD hE

/-- A connected block in any no-cross-edge partition is precisely one
actual graph component, not an arbitrary grouping (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem overlapPartition_block_eq_component (Q : α → Finset δ) (F : Finset α)
    (C : Finset (Finset α)) (hC : IsOverlapPartition Q F C)
    (B : Finset α) (hB : B ∈ C) :
    ∃ K, mixedComponent Q F K = B := by
  have hsub (B : Finset α) (hB : B ∈ C) : B ⊆ F := by
    rw [← hC.1]
    intro D hD
    exact Finset.mem_biUnion.mpr ⟨B,hB,hD⟩
  obtain ⟨D,hD⟩ := (hC.2.1 B hB).1
  let d : ↥F := ⟨D,hsub B hB hD⟩
  let G := (overlapGraph Q).induce (F : Set _)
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
    let f : ((overlapGraph Q).induce (B : Set _)) →g G :=
      { toFun := fun a => ⟨a.val,hsub B hB a.property⟩
        map_rel' := by intro a b hab; exact hab }
    have hr := ((hC.2.1 B hB).2.preconnected ⟨E,hEB⟩ ⟨D,hD⟩).map f
    exact ConnectedComponent.sound hr

/-- The source's grouping is unique, including the empty family. -/
theorem overlapPartition_unique (Q : α → Finset δ) (F : Finset α)
    (C : Finset (Finset α)) (hC : IsOverlapPartition Q F C) :
    C = mixedComponents Q F := by
  apply Finset.Subset.antisymm
  · intro B hB
    exact (mem_mixedComponents Q F B).mpr
      (overlapPartition_block_eq_component Q F C hC B hB)
  · intro B hB
    obtain ⟨K,rfl⟩ := (mem_mixedComponents Q F B).mp hB
    obtain ⟨D,hD⟩ := mixedComponent_nonempty Q F K
    have hDF := mixedComponent_subset Q F K hD
    rw [← hC.1] at hDF
    obtain ⟨B',hB',hDB'⟩ := Finset.mem_biUnion.mp hDF
    obtain ⟨K',hK'⟩ := overlapPartition_block_eq_component Q F C hC B' hB'
    have hDK := ((mem_mixedComponent Q F K D).mp hD).choose_spec
    have hDK' := ((mem_mixedComponent Q F K' D).mp (hK'.symm ▸ hDB')).choose_spec
    have hKK' : K = K' := hDK.symm.trans hDK'
    simpa only [hKK', hK'] using hB'

/-- Products factor exactly over the unique overlap components,
without any convergence assumption (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem overlapPartition_weight (Q : α → Finset δ) (w : α → ENNReal) (F : Finset α)
    (C : Finset (Finset α)) (hC : IsOverlapPartition Q F C) :
    (∏ D ∈ F, w D) =
      ∏ B ∈ C, ∏ D ∈ B, w D := by
  rw [← hC.1]
  apply Finset.prod_biUnion
  intro B hB B' hB' hne
  apply Finset.disjoint_left.mpr
  intro D hD hD'
  exact (hC.2.2 hB hB' hne D hD D hD').1 rfl

end
end TiltedIsing.Impl.Sos.EnlargedGas
end
