-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryComponentDeletion
public import TiltedIsing.Impl.Sos.PlanarHistoryDefectTransport

/-! # Enlarged patterns under planar component deletion

The selected history retains one enlarged component. This module records
the local data needed to identify its own enlarged graph with that
component (§6.4 [`sec:sos-physical-limit`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {φ : PlanarFootprintReference}

/-- Rebased retained inner defects preserve their isolated excess. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_defectExcess
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).defectExcess (h.selectedPlanarDefectEquiv β A d) =
      h.defectExcess d.1 := by
  cases d with
  | mk d hd =>
    cases d with
    | inl a => rfl
    | inr g =>
      let g' : ↥(h.selectedInnerSubfamily β A) :=
        ⟨g, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hd⟩⟩⟩
      let mid := h.selectedIntermediate β A
      have hρ : tetris 1 mid.1 = mid.1 :=
        tetris_eq_self_of_antitone 1 mid.1
          (planarHistory_state_ends mid 1 (φ.ends 1))
          (h.selectedIntermediate_antitoneOne β A)
      have hlocal : ∀ q ∈ h.selectedInnerSubfamily β A, ∀ c,
          axisPlanePoint 1 c ∈ nbhd2 (axisDefectSupport 1 q.1.1 h.intermediate.1) →
            h.intermediate.1 c = mid.1 c := by
        intro q hq c hc
        obtain ⟨hq0, hkeep⟩ := (Finset.mem_filter.mp hq).2
        exact (h.selectedIntermediate_eq_on_innerNeighborhood β A
          ⟨q, hq0⟩ hkeep c hc).symm
      have he := planarHistory_rebaseFamilyEquiv_excess 1 h.intermediate.1 mid.1
        (h.selectedInnerSubfamily β A) hρ
        (h.selectedIntermediate_antitoneTwo β A) hlocal g'
      have hmap : h.selectedPlanarDefectEquiv β A ⟨Sum.inr g, hd⟩ =
          Sum.inr (h.selectedInnerRebaseEquiv β A g') := rfl
      rw [hmap]
      simp only [SosFinitePlanarHistory.defectExcess,
        SosFinitePlanarHistory.selectedPlanarHistory]
      exact_mod_cast he

/-- Allocates the same isolated excess to every retained base
component after deleting the other enlarged components. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_componentExcess
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).componentExcess
      (h.selectedPlanarHistory_componentEquiv β A C) = h.componentExcess C.1 := by
  let e := h.selectedPlanarDefectEquiv β A
  let keep : h.Defect → Prop := h.selectedByEnlargedComponent β A
  let f : h.Defect → ℝ := fun d => if d ∈ C.1.supp then h.defectExcess d else 0
  let s := Finset.univ.filter keep
  have hcomponent_keep (d : h.Defect) (hd : d ∈ C.1.supp) : keep d := by
    change h.overlapGraph.connectedComponentMk d ∈ A.supp
    rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd]
    exact C.2
  have hsumOld : (∑ d : h.Defect, f d) = ∑ d ∈ s, f d := by
    symm
    apply Finset.sum_subset (Finset.subset_univ s)
    intro d hd hs
    have hnot : d ∉ C.1.supp := by
      intro hmem
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomponent_keep d hmem⟩)
    change (if d ∈ C.1.supp then h.defectExcess d else 0) = 0
    rw [if_neg hnot]
  have hold : (∑ d : {d : h.Defect // keep d}, f d.1) = h.componentExcess C.1 := by
    unfold SosFinitePlanarHistory.componentExcess
    rw [← Finset.sum_subtype (p := keep) s (by simp [s]) f]
    exact hsumOld.symm
  calc
    (h.selectedPlanarHistory β A).componentExcess
        (h.selectedPlanarHistory_componentEquiv β A C) =
        ∑ d : {d : h.Defect // keep d}, f d.1 := by
      unfold SosFinitePlanarHistory.componentExcess
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro d _
      have hmem := h.selectedPlanarHistory_componentEquiv_mem β A C d
      change (if e d ∈ (h.selectedPlanarHistory_componentEquiv β A C).supp then
          (h.selectedPlanarHistory β A).defectExcess (e d) else 0) = f d.1
      by_cases hC : d.1 ∈ C.1.supp
      · have hnew : e d ∈ (h.selectedPlanarHistory_componentEquiv β A C).supp :=
          hmem.mpr hC
        simp only [if_pos hnew, if_pos hC, f]
        rw [h.selectedPlanarDefectEquiv_defectExcess β A d]
      · have hnew : e d ∉ (h.selectedPlanarHistory_componentEquiv β A C).supp :=
          fun hm => hC (hmem.mp hm)
        simp only [if_neg hnew, if_neg hC, f]
    _ = h.componentExcess C.1 := hold

/-- The component-deletion equivalence preserves the full carried physical
footprint of each retained base component. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_componentFootprint
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).componentFootprint
      (h.selectedPlanarHistory_componentEquiv β A C) = h.componentFootprint C.1 := by
  let e := h.selectedPlanarDefectEquiv β A
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd, hdr⟩ := Set.mem_iUnion₂.mp hr
    let x := e.symm d
    have hx : e x = d := e.apply_symm_apply d
    have hcomponent := h.selectedPlanarHistory_componentEquiv_mem β A C x
    have hnewmem : e x ∈ (h.selectedPlanarHistory_componentEquiv β A C).supp := by
      simpa only [hx] using hd
    have holdmem : x.1 ∈ C.1.supp := by
      exact hcomponent.mp hnewmem
    have hfoot := h.selectedPlanarDefectEquiv_assignedFootprint_eq β A x
    rw [hx] at hfoot
    have hdr' : r ∈ h.assignedFootprint x.1 := by
      rw [← hfoot]
      exact hdr
    exact Set.mem_iUnion₂.mpr ⟨x.1, holdmem, hdr'⟩
  · intro hr
    obtain ⟨d, hd, hdr⟩ := Set.mem_iUnion₂.mp hr
    have hkeep : h.selectedByEnlargedComponent β A d := by
      change h.overlapGraph.connectedComponentMk d ∈ A.supp
      rw [(SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hd]
      exact C.2
    let x : {d : h.Defect // h.selectedByEnlargedComponent β A d} := ⟨d, hkeep⟩
    have hcomponent := h.selectedPlanarHistory_componentEquiv_mem β A C x
    have hxmem : h.selectedPlanarDefectEquiv β A x ∈
        (h.selectedPlanarHistory_componentEquiv β A C).supp := hcomponent.mpr hd
    have hfoot := h.selectedPlanarDefectEquiv_assignedFootprint_eq β A x
    have hdr' : r ∈ (h.selectedPlanarHistory β A).assignedFootprint
        (h.selectedPlanarDefectEquiv β A x) := by
      rw [hfoot]
      exact hdr
    exact Set.mem_iUnion₂.mpr
      ⟨h.selectedPlanarDefectEquiv β A x, hxmem, hdr'⟩

/-- The selected history has exactly the same finite planar tiles in the
component corresponding to an old retained base component. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_componentTiles
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).componentTiles
      (h.selectedPlanarHistory_componentEquiv β A C) = h.componentTiles C.1 := by
  apply Finset.coe_injective
  simp only [SosFinitePlanarHistory.componentTiles, Finset.coe_image,
    Set.Finite.coe_toFinset]
  rw [h.selectedPlanarHistory_componentFootprint β A C]

/-- The retained defect equivalence preserves the stack-cover face set.
For inner defects this uses the local agreement and support equality of the
actual rebase. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_coverFaces
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).coverFaces (h.selectedPlanarDefectEquiv β A d) =
      h.coverFaces d.1 := by
  cases d with
  | mk d hd =>
    cases d with
    | inl a => rfl
    | inr g =>
      change (h.selectedPlanarHistory β A).innerFootprint
          (h.selectedInnerRebaseEquiv β A
            ⟨g.1, Finset.mem_filter.mpr ⟨g.2, ⟨g.2, hd⟩⟩⟩) ∩
          orientedReferenceFaces φ.spin =
        h.innerFootprint g ∩ orientedReferenceFaces φ.spin
      rw [h.selectedInnerFootprint_eq β A g hd]

/-- The normal labels of the retained outer and inner defects are preserved. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_defectAxis
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).defectAxis (h.selectedPlanarDefectEquiv β A d) =
      h.defectAxis d.1 := by
  cases d with
  | mk d hd => cases d <;> rfl

/-- Every actual normal-and-slot slice and its planar tile set is unchanged
under component deletion. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_sliceFaces
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d})
    (v : Square) (j : Fin 3) :
    (h.selectedPlanarHistory β A).sliceFaces (h.selectedPlanarDefectEquiv β A d) v j =
      h.sliceFaces d.1 v j := by
  simp only [SosFinitePlanarHistory.sliceFaces,
    h.selectedPlanarDefectEquiv_coverFaces β A d,
    h.selectedPlanarDefectEquiv_defectAxis β A d]

/-- The nonempty incidence slots agree under the retained defect
equivalence. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_sliceSlots
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d}) :
    (h.selectedPlanarHistory β A).sliceSlots (h.selectedPlanarDefectEquiv β A d) =
      h.sliceSlots d.1 := by
  unfold SosFinitePlanarHistory.sliceSlots
  rw [h.selectedPlanarDefectEquiv_coverFaces β A d,
    h.selectedPlanarDefectEquiv_defectAxis β A d]

/-- The slice tile sets, including their cardinalities, are preserved by
component deletion. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_sliceTiles
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d})
    (p : Square × Fin 3) :
    (h.selectedPlanarHistory β A).sliceTiles (h.selectedPlanarDefectEquiv β A d) p =
      h.sliceTiles d.1 p := by
  apply Finset.ext
  intro t
  simp [SosFinitePlanarHistory.sliceTiles,
    h.selectedPlanarDefectEquiv_sliceFaces β A d p.1 p.2]

/-- A retained-slice test agrees for corresponding defects and base
components. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_retainedSlice_iff
    (h : SosFinitePlanarHistory φ) (β L : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp})
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d})
    (p : Square × Fin 3) :
    (h.selectedPlanarHistory β A).retainedSlice
        (h.selectedPlanarHistory_componentEquiv β A C) L
        (h.selectedPlanarDefectEquiv β A d) p ↔
      h.retainedSlice C.1 L d.1 p := by
  have hcomponent := h.selectedPlanarHistory_componentEquiv_mem β A C d
  simp only [SosFinitePlanarHistory.retainedSlice, hcomponent,
    h.selectedPlanarDefectEquiv_sliceSlots β A d,
    h.selectedPlanarDefectEquiv_sliceTiles β A d p]

/-- The union of retained slice tiles agrees for corresponding components
of the original and selected histories. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_retainedSliceTiles
    (h : SosFinitePlanarHistory φ) (β L : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).retainedSliceTiles
      (h.selectedPlanarHistory_componentEquiv β A C) L = h.retainedSliceTiles C.1 L := by
  let e := h.selectedPlanarDefectEquiv β A
  ext t
  constructor
  · intro ht
    obtain ⟨d, hdt⟩ := Set.mem_iUnion.mp ht
    obtain ⟨p, hdp⟩ := Set.mem_iUnion.mp hdt
    obtain ⟨hr, htile⟩ := Set.mem_iUnion.mp hdp
    let x := e.symm d
    have hx : e x = d := e.apply_symm_apply d
    have hnewmem := h.selectedPlanarHistory_componentEquiv_mem β A C x
    have hxmem : x.1 ∈ C.1.supp := by
      apply hnewmem.mp
      rw [hx]
      exact hr.1
    have hret : (h.selectedPlanarHistory β A).retainedSlice
        (h.selectedPlanarHistory_componentEquiv β A C) L (e x) p := by
      rw [hx]
      exact hr
    have hretOld := (h.selectedPlanarHistory_retainedSlice_iff β L A C x p).mp hret
    have htile' : t ∈ ((h.selectedPlanarHistory β A).sliceTiles (e x) p : Set _) := by
      rw [hx]
      exact htile
    have htileOld : t ∈ (h.sliceTiles x.1 p : Set _) := by
      rw [← h.selectedPlanarDefectEquiv_sliceTiles β A x p]
      exact htile'
    exact Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨p,
      Set.mem_iUnion.mpr ⟨hretOld, htileOld⟩⟩⟩
  · intro ht
    obtain ⟨d, hdt⟩ := Set.mem_iUnion.mp ht
    obtain ⟨p, hdp⟩ := Set.mem_iUnion.mp hdt
    obtain ⟨hr, htile⟩ := Set.mem_iUnion.mp hdp
    have hkeep : h.selectedByEnlargedComponent β A d := by
      change h.overlapGraph.connectedComponentMk d ∈ A.supp
      have hdC := (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hr.1
      rw [hdC]
      exact C.2
    let x : {d : h.Defect // h.selectedByEnlargedComponent β A d} := ⟨d, hkeep⟩
    have hretOld : h.retainedSlice C.1 L x.1 p := by simpa only using hr
    have hretNew := (h.selectedPlanarHistory_retainedSlice_iff β L A C x p).mpr hretOld
    have htileNew : t ∈ ((h.selectedPlanarHistory β A).sliceTiles (e x) p : Set _) := by
      rw [h.selectedPlanarDefectEquiv_sliceTiles β A x p]
      exact htile
    exact Set.mem_iUnion.mpr ⟨e x, Set.mem_iUnion.mpr ⟨p,
      Set.mem_iUnion.mpr ⟨hretNew, htileNew⟩⟩⟩

/-- The tube union in the planar enlargement, indexed by retained long
normal-and-slot slices. -/
def SosFinitePlanarHistory.retainedSliceTubeUnion (h : SosFinitePlanarHistory φ)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) : Set (HexVertex × HexVertex) :=
  ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice C L d p), h.sliceTube d p R

/-- Corresponding retained slices determine the same actual planar tube. -/
theorem SosFinitePlanarHistory.selectedPlanarDefectEquiv_sliceTube
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (d : {d : h.Defect // h.selectedByEnlargedComponent β A d})
    (p : Square × Fin 3) (R : ℝ) :
    (h.selectedPlanarHistory β A).sliceTube
        (h.selectedPlanarDefectEquiv β A d) p R = h.sliceTube d.1 p R := by
  unfold SosFinitePlanarHistory.sliceTube
  rw [h.selectedPlanarDefectEquiv_sliceTiles β A d p]

/-- Deletion preserves the union of retained planar tubes for corresponding
base components. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_retainedSliceTubeUnion
    (h : SosFinitePlanarHistory φ) (β L R : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).retainedSliceTubeUnion
      (h.selectedPlanarHistory_componentEquiv β A C) L R =
        h.retainedSliceTubeUnion C.1 L R := by
  let e := h.selectedPlanarDefectEquiv β A
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hq
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hd
    obtain ⟨hr, hq⟩ := Set.mem_iUnion.mp hp
    let x := e.symm d
    have hx : e x = d := e.apply_symm_apply d
    have hnewmem := h.selectedPlanarHistory_componentEquiv_mem β A C x
    have hxmem : x.1 ∈ C.1.supp := by
      apply hnewmem.mp
      rw [hx]
      exact hr.1
    have hret : (h.selectedPlanarHistory β A).retainedSlice
        (h.selectedPlanarHistory_componentEquiv β A C) L (e x) p := by
      rw [hx]
      exact hr
    have hretOld := (h.selectedPlanarHistory_retainedSlice_iff β L A C x p).mp hret
    have hq' : q ∈ (h.selectedPlanarHistory β A).sliceTube (e x) p R := by
      rw [hx]
      exact hq
    have hqOld : q ∈ h.sliceTube x.1 p R := by
      rw [← h.selectedPlanarDefectEquiv_sliceTube β A x p R]
      exact hq'
    exact Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨p,
      Set.mem_iUnion.mpr ⟨hretOld, hqOld⟩⟩⟩
  · intro hq
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hq
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hd
    obtain ⟨hr, hq⟩ := Set.mem_iUnion.mp hp
    have hkeep : h.selectedByEnlargedComponent β A d := by
      change h.overlapGraph.connectedComponentMk d ∈ A.supp
      have hdC := (SimpleGraph.ConnectedComponent.mem_supp_iff C.1 d).mp hr.1
      rw [hdC]
      exact C.2
    let x : {d : h.Defect // h.selectedByEnlargedComponent β A d} := ⟨d, hkeep⟩
    have hretOld : h.retainedSlice C.1 L x.1 p := by
      change h.retainedSlice C.1 L d p
      exact hr
    have hretNew := (h.selectedPlanarHistory_retainedSlice_iff β L A C x p).mpr hretOld
    have hqNew : q ∈ (h.selectedPlanarHistory β A).sliceTube
        (h.selectedPlanarDefectEquiv β A x) p R := by
      rw [h.selectedPlanarDefectEquiv_sliceTube β A x p R]
      exact hq
    exact Set.mem_iUnion.mpr ⟨h.selectedPlanarDefectEquiv β A x,
      Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hretNew, hqNew⟩⟩⟩

/-- The deterministic slice enlargement is unchanged by deleting all other
enlarged components. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_sliceEnlargement
    (h : SosFinitePlanarHistory φ) (β L R : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).sliceEnlargement
        (h.selectedPlanarHistory_componentEquiv β A C) L R =
      h.sliceEnlargement C.1 L R := by
  change (h.selectedPlanarHistory β A).retainedSliceTubeUnion
      (h.selectedPlanarHistory_componentEquiv β A C) L R ∪
      ((h.selectedPlanarHistory β A).componentTiles
        (h.selectedPlanarHistory_componentEquiv β A C) : Set _) \
        (h.selectedPlanarHistory β A).retainedSliceTiles
          (h.selectedPlanarHistory_componentEquiv β A C) L =
    h.retainedSliceTubeUnion C.1 L R ∪
      (h.componentTiles C.1 : Set _) \ h.retainedSliceTiles C.1 L
  rw [h.selectedPlanarHistory_retainedSliceTubeUnion β L R A C,
    h.selectedPlanarHistory_componentTiles β A C,
    h.selectedPlanarHistory_retainedSliceTiles β L A C]

/-- The source high/low selected pattern of every retained base component
is the same before and after deletion. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_selectedPattern
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (C : {C : h.overlapGraph.ConnectedComponent // C ∈ A.supp}) :
    (h.selectedPlanarHistory β A).selectedPattern β
        (h.selectedPlanarHistory_componentEquiv β A C) = h.selectedPattern β C.1 := by
  unfold SosFinitePlanarHistory.selectedPattern
  rw [h.selectedPlanarHistory_componentTiles β A C,
    h.selectedPlanarHistory_componentExcess β A C,
    h.selectedPlanarHistory_sliceEnlargement β (historyLength β) (historyRadius β) A C]

/-- The enlarged overlap graph of the selected history is isomorphic to the
original enlarged graph induced on the chosen connected component. -/
def SosFinitePlanarHistory.selectedPlanarHistory_enlargedGraphIso
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.enlargedGraph β).induce {C | C ∈ A.supp} ≃g
      (h.selectedPlanarHistory β A).enlargedGraph β where
  toEquiv := h.selectedPlanarHistory_componentEquiv β A
  map_rel_iff' := by
    intro C D
    let e := h.selectedPlanarHistory_componentEquiv β A
    change (e C ≠ e D ∧
      ((h.selectedPlanarHistory β A).selectedPattern β (e C) ∩
        (h.selectedPlanarHistory β A).selectedPattern β (e D)).Nonempty) ↔
      (C.1 ≠ D.1 ∧
        (h.selectedPattern β C.1 ∩ h.selectedPattern β D.1).Nonempty)
    rw [e.injective.ne_iff,
      h.selectedPlanarHistory_selectedPattern β A C,
      h.selectedPlanarHistory_selectedPattern β A D]
    constructor
    · rintro ⟨hne, hint⟩
      exact ⟨fun hval => hne (Subtype.ext hval), hint⟩
    · rintro ⟨hne, hint⟩
      exact ⟨fun heq => hne (congrArg Subtype.val heq), hint⟩

/-- The union of selected patterns in the deleted history is the enlarged
union of the chosen original component, by the selected component
equivalence. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_enlargedUnion
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (⋃ C : (h.selectedPlanarHistory β A).overlapGraph.ConnectedComponent,
      (h.selectedPlanarHistory β A).selectedPattern β C) =
      h.planarEnlargedComponentPattern β A := by
  let e := h.selectedPlanarHistory_componentEquiv β A
  unfold planarEnlargedComponentPattern
  rw [← e.surjective.iUnion_comp, Set.iUnion_subtype]
  apply Set.iUnion_congr
  intro C
  apply Set.iUnion_congr
  intro hC
  exact h.selectedPlanarHistory_selectedPattern β A ⟨C, hC⟩

/-- When the enlarged component pattern is represented by a finite planar
pattern, the selected history is a summand-included history of exactly that
pattern. -/
theorem SosFinitePlanarHistory.selectedPlanarHistory_summandIncluded
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set (HexVertex × HexVertex)) = h.planarEnlargedComponentPattern β A) :
    (h.selectedPlanarHistory β A).summandIncluded β P := by
  have hnonempty : Nonempty (h.selectedPlanarHistory β A).overlapGraph.ConnectedComponent := by
    obtain ⟨C, hC⟩ := A.exists_rep
    exact ⟨h.selectedPlanarHistory_componentEquiv β A ⟨C, hC⟩⟩
  have hconnected : ((h.selectedPlanarHistory β A).enlargedGraph β).Connected := by
    have hsource : ((h.enlargedGraph β).induce {C | C ∈ A.supp}).Connected := by
      change A.toSimpleGraph.Connected
      exact SimpleGraph.ConnectedComponent.connected_toSimpleGraph A
    exact (h.selectedPlanarHistory_enlargedGraphIso β A).connected_iff.mp hsource
  unfold SosFinitePlanarHistory.summandIncluded
  refine ⟨hnonempty, hconnected, ?_⟩
  rw [h.selectedPlanarHistory_enlargedUnion β A, hP]

/-!
## Selected planar component deletion

### `selectedPlanarHistory_enlargedGraphIso`

```lean
def SosFinitePlanarHistory.selectedPlanarHistory_enlargedGraphIso
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (h.enlargedGraph β).induce {C | C ∈ A.supp} ≃g
      (h.selectedPlanarHistory β A).enlargedGraph β
```

* `h, β, A` are the arbitrary finite planar history, temperature, and enlarged component.
* The induced subgraph restricts exactly to `A.supp`; vertices are matched by the retained base-component equivalence.
* Adjacency is preserved because every retained selected pattern is exactly equal before and after deletion.

### `selectedPlanarHistory_enlargedUnion`

```lean
theorem SosFinitePlanarHistory.selectedPlanarHistory_enlargedUnion
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent) :
    (⋃ C : (h.selectedPlanarHistory β A).overlapGraph.ConnectedComponent,
      (h.selectedPlanarHistory β A).selectedPattern β C) =
      h.planarEnlargedComponentPattern β A
```

* The left side is the selected history's enlarged-pattern union over every retained base component.
* The right side is the original history's pattern union over `A.supp`.
* The equality follows from the selected component equivalence and exact selected-pattern preservation.

### `selectedPlanarHistory_summandIncluded`

```lean
theorem SosFinitePlanarHistory.selectedPlanarHistory_summandIncluded
    (h : SosFinitePlanarHistory φ) (β : ℝ)
    (A : (h.enlargedGraph β).ConnectedComponent)
    (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set (HexVertex × HexVertex)) = h.planarEnlargedComponentPattern β A) :
    (h.selectedPlanarHistory β A).summandIncluded β P
```

* The retained base graph is nonempty because `A` has a representative.
* Its enlarged graph is connected by transport of the connected component graph through the graph isomorphism.
* Its exact union clause is the preceding equality rewritten with the supplied finite representation `hP`.
* This helper deliberately records the remaining constructor input: a finite planar pattern representing the enlarged component union.

-/

end
end TiltedIsing.Impl.Sos
end
