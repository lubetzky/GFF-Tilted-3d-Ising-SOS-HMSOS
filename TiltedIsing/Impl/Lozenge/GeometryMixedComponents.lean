-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedGasGeometry

/-!
# Actual components of an enlarged-pattern overlap graph

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: components are nonempty families of genuine supports,
with exact union and no overlap edges between different components.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set SimpleGraph TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One actual connected component of the overlap graph on F,
returned on the original support carrier (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponent (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    Finset (Finset Square) :=
  C.supp.toFinite.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_mixedComponent (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent)
    (D : Finset Square) :
    D ∈ mixedComponent φ β hR F C ↔ ∃ hD : D ∈ F,
      ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩ = C := by
  simp only [mixedComponent, Finset.mem_map, Set.Finite.mem_toFinset,
    ConnectedComponent.mem_supp_iff, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨D,hD⟩,hC,rfl⟩
    exact ⟨hD,hC⟩
  · rintro ⟨hD,hC⟩
    exact ⟨⟨D,hD⟩,hC,rfl⟩

/-- The canonical finite set of components (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
def mixedComponents (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square)) :
    Finset (Finset (Finset Square)) :=
  (Set.finite_range (mixedComponent φ β hR F)).toFinset

@[simp] theorem mem_mixedComponents (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (B : Finset (Finset Square)) :
    B ∈ mixedComponents φ β hR F ↔ ∃ C, mixedComponent φ β hR F C = B := by
  simp [mixedComponents]

theorem mixedComponent_nonempty (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    (mixedComponent φ β hR F C).Nonempty := by
  obtain ⟨D,hD⟩ := C.nonempty_supp
  exact ⟨D.val,(mem_mixedComponent φ β hR F C D.val).mpr
    ⟨D.property,(C.mem_supp_iff D).mp hD⟩⟩

theorem mixedComponent_subset (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    mixedComponent φ β hR F C ⊆ F := by
  intro D hD
  exact ((mem_mixedComponent φ β hR F C D).mp hD).choose

/-- The components cover every defect exactly (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponents_union (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square)) :
    (mixedComponents φ β hR F).biUnion id = F := by
  ext D
  simp only [Finset.mem_biUnion, mem_mixedComponents, id_eq]
  constructor
  · rintro ⟨B,⟨C,rfl⟩,hD⟩
    exact mixedComponent_subset φ β hR F C hD
  · intro hD
    let C := ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).connectedComponentMk ⟨D,hD⟩
    exact ⟨mixedComponent φ β hR F C,⟨C,rfl⟩,
      (mem_mixedComponent φ β hR F C D).mpr ⟨hD,rfl⟩⟩

/-- Each returned family is connected in the actual overlap graph. -/
theorem mixedComponent_connected (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent) :
    ((enlargedPatternOverlapGraph φ β hR).induce
      (mixedComponent φ β hR F C : Set _)).Connected := by
  let e : C ≃ ↥(mixedComponent φ β hR F C) :=
    { toFun := fun D => ⟨D.val.val,(mem_mixedComponent φ β hR F C D.val.val).mpr
          ⟨D.val.property,(C.mem_supp_iff D.val).mp D.property⟩⟩
      invFun := fun D => ⟨⟨D.val,mixedComponent_subset φ β hR F C D.property⟩,
        (C.mem_supp_iff _).mpr ((mem_mixedComponent φ β hR F C D.val).mp D.property).choose_spec⟩
      left_inv := by intro D; rfl
      right_inv := by intro D; rfl }
  let g : C.toSimpleGraph ≃g ((enlargedPatternOverlapGraph φ β hR).induce
      (mixedComponent φ β hR F C : Set _)) :=
    { toEquiv := e
      map_rel_iff' := by intro D E; rfl }
  exact g.connected_iff.mp C.connected_toSimpleGraph

/-- Different components have disjoint enlarged-pattern unions,
as well as disjoint support families (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedComponent_cross_disjoint (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ TiltedIsing.Impl.Sos.historyRadius β) (F : Finset (Finset Square))
    (C C' : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).ConnectedComponent)
    (hne : C ≠ C') (D E : Finset Square)
    (hD : D ∈ mixedComponent φ β hR F C) (hE : E ∈ mixedComponent φ β hR F C') :
    D ≠ E ∧ Disjoint (enlargedPattern φ β hR D) (enlargedPattern φ β hR E) := by
  obtain ⟨hDF,hDC⟩ := (mem_mixedComponent φ β hR F C D).mp hD
  obtain ⟨hEF,hEC⟩ := (mem_mixedComponent φ β hR F C' E).mp hE
  have hDE : D ≠ E := by
    intro h
    subst E
    exact hne (hDC.symm.trans hEC)
  refine ⟨hDE,?_⟩
  by_contra hd
  have ha : ((enlargedPatternOverlapGraph φ β hR).induce (F : Set _)).Adj
      ⟨D,hDF⟩ ⟨E,hEF⟩ := ⟨hDE,hd⟩
  have he := ConnectedComponent.connectedComponentMk_eq_of_adj ha
  exact hne (hDC.symm.trans (he.trans hEC))

end
end TiltedIsing.Impl.Lozenge
