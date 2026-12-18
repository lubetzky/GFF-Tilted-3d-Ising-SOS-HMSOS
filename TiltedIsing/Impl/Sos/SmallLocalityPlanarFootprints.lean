-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityConfinement

/-! # Actual planar two-step footprints

The plane side of the proof of Lemma 4.13 [`lem:sos-small-locality`] uses finite, unsaturated supports.
These definitions apply the source carrier formula to the actual two
planar families; no periodic copy is used to define a planar footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}

namespace SosLocalPlanarHistory

/-- The actual outer family, without an ordering (Definition 3.14 [`def:history-footprint`]). -/
abbrev OuterDefect (h : SosLocalPlanarHistory φ S) := ↥h.outerDefects

/-- The actual inner family, based on the planar intermediate (Definition 3.14 [`def:history-footprint`]). -/
abbrev InnerDefect (h : SosLocalPlanarHistory φ S) := ↥h.innerDefects

/-- The full dot-and-wall footprint of a planar outer defect (Definition 3.14 [`def:history-footprint`]). -/
def outerFootprint (h : SosLocalPlanarHistory φ S) (d : h.OuterDefect) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 0 φ.1 (nbhd2 (axisDefectSupport 0 d.1.1.1 φ.1))

/-- The unchanged-face or creating-owner carrier on the planar intermediate
(Definition 3.14 [`def:history-footprint`]), retaining all creating owners. -/
def faceCarrier (h : SosLocalPlanarHistory φ S) (q : OrientedReferenceFace) :
    Set OrientedReferenceFace :=
  sosLocalityFaceCarrier h.outerDefects φ.1 h.intermediate.1
    (fun d => d.1.1) (fun d => axisDefectSupport 0 d.1.1 φ.1) q

/-- Inner footprint before carrying, with its actual intermediate reference
and unsaturated planar support (Definition 3.14 [`def:history-footprint`]). -/
def innerFootprint (h : SosLocalPlanarHistory φ S) (d : h.InnerDefect) :
    Set OrientedReferenceFace :=
  axisReferenceFootprint 1 h.intermediate.1
    (nbhd2 (axisDefectSupport 1 d.1.1.1 h.intermediate.1))

/-- The carried planar inner footprint is the full carrier union (Definition 3.14 [`def:history-footprint`]). -/
def carriedFootprint (h : SosLocalPlanarHistory φ S) (d : h.InnerDefect) :
    Set OrientedReferenceFace := ⋃ q ∈ h.innerFootprint d, h.faceCarrier q

/-- Both actual planar families, with their direction labels (Definition 3.14 [`def:history-footprint`]). -/
abbrev Defect (h : SosLocalPlanarHistory φ S) := h.OuterDefect ⊕ h.InnerDefect

/-- Assign the outer or carried inner footprint (Definition 3.14 [`def:history-footprint`]). -/
def assignedFootprint (h : SosLocalPlanarHistory φ S) : h.Defect → Set OrientedReferenceFace :=
  Sum.elim h.outerFootprint h.carriedFootprint

/-- The plane overlap graph uses the actual physical footprints (Definition 3.14 [`def:history-footprint`]). -/
def overlapGraph (h : SosLocalPlanarHistory φ S) : SimpleGraph h.Defect where
  Adj a b := a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty
  symm := ⟨fun _ _ hab => ⟨hab.1.symm, by simpa [Set.inter_comm] using hab.2⟩⟩
  loopless := ⟨fun _ haa => haa.1 rfl⟩

/-- A planar history component's source footprint (Definition 3.14 [`def:history-footprint`]). -/
def componentFootprint (h : SosLocalPlanarHistory φ S)
    (C : h.overlapGraph.ConnectedComponent) : Set OrientedReferenceFace :=
  ⋃ d ∈ C.supp, h.assignedFootprint d

/-- The physical footprint union of the complete planar history. -/
def footprint (h : SosLocalPlanarHistory φ S) : Set OrientedReferenceFace :=
  ⋃ d, h.assignedFootprint d

theorem faceCarrier_subset (h : SosLocalPlanarHistory φ S) (q : OrientedReferenceFace) :
    h.faceCarrier q ⊆ orientedReferenceFaces φ.1 := by
  rintro r (hr | ⟨d, _, _, hr⟩)
  · exact hr.1 ▸ hr.2.2
  · exact hr.1

theorem assignedFootprint_subset (h : SosLocalPlanarHistory φ S) (d : h.Defect) :
    h.assignedFootprint d ⊆ orientedReferenceFaces φ.1 := by
  cases d with
  | inl a => exact fun _ hr => hr.1
  | inr a =>
    intro r hr
    obtain ⟨q, _, hr⟩ := Set.mem_iUnion₂.mp hr
    exact h.faceCarrier_subset q hr

theorem footprint_subset (h : SosLocalPlanarHistory φ S) :
    h.footprint ⊆ orientedReferenceFaces φ.1 := by
  intro r hr
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hr
  exact h.assignedFootprint_subset d hd

/-- No oriented reference face belongs to two different plane components. -/
theorem componentFootprint_disjoint (h : SosLocalPlanarHistory φ S)
    (C D : h.overlapGraph.ConnectedComponent) (hne : C ≠ D) :
    Disjoint (h.componentFootprint C) (h.componentFootprint D) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hr
  obtain ⟨b, hb, hrb⟩ := Set.mem_iUnion₂.mp hs
  have heq : a ≠ b := by
    intro hab
    subst b
    exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff D a).mp hb))
  have hadj : h.overlapGraph.Adj a b := ⟨heq, r, hra, hrb⟩
  have hbC := C.mem_supp_of_adj_mem_supp ha hadj
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mp hbC).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff D b).mp hb))

/-- Every assigned face lies in its unique component; no component index
is an extra multiplicity in the planar coefficient (Definition 3.14 [`def:history-footprint`]). -/
theorem footprint_eq_components (h : SosLocalPlanarHistory φ S) :
    h.footprint = ⋃ C, h.componentFootprint C := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨h.overlapGraph.connectedComponentMk d,
      Set.mem_iUnion₂.mpr ⟨d, by simp, hd⟩⟩
  · intro hr
    obtain ⟨C, hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hr
    exact Set.mem_iUnion.mpr ⟨d, hd⟩

/-- The planar stack cover consists exactly of the outer footprints and
the common-reference portions of the inner footprints in the component.
Every creating owner's footprint belongs to that same component; this
derives the carrier-union reduction rather than assuming an owner choice
(the proof of Lemma 3.20 [`lem:sos-stack-cover`], used in the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem componentFootprint_eq_outer_union_common (h : SosLocalPlanarHistory φ S)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      (⋃ a : h.OuterDefect, ⋃ (_ : Sum.inl a ∈ C.supp), h.outerFootprint a) ∪
      (⋃ g : h.InnerDefect, ⋃ (_ : Sum.inr g ∈ C.supp),
        h.innerFootprint g ∩ orientedReferenceFaces φ.1) := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd, hrd⟩ := Set.mem_iUnion₂.mp hr
    cases d with
    | inl a => exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hd, hrd⟩)
    | inr g =>
      obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hrd
      rcases hqr with hcommon | ⟨a, ha, hnew, hra⟩
      · rcases hcommon with ⟨rfl, _, hrφ⟩
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, hd, hq, hrφ⟩)
      · let a' : h.OuterDefect := ⟨a, ha⟩
        have hrg : r ∈ h.carriedFootprint g :=
          Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨a, ha, hnew, hra⟩⟩
        have hadj : h.overlapGraph.Adj (Sum.inr g) (Sum.inl a') :=
          ⟨by simp, r, hrg, hra⟩
        exact Or.inl (Set.mem_iUnion₂.mpr
          ⟨a', C.mem_supp_of_adj_mem_supp hd hadj, hra⟩)
  · rintro (hr | hr)
    · obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hr
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hra⟩
    · obtain ⟨g, hg, hrg⟩ := Set.mem_iUnion₂.mp hr
      refine Set.mem_iUnion₂.mpr ⟨Sum.inr g, hg, ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hrg.1, Or.inl ⟨rfl, hrg.1.1, hrg.2⟩⟩

end SosLocalPlanarHistory

end
end TiltedIsing.Impl.Sos
end
