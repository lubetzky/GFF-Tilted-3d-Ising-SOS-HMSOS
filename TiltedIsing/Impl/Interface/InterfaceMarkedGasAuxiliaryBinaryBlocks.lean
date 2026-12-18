-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryFootprint
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents

/-! # Expanded overlap blocks under independent auxiliary insertion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Z" => auxiliaryUnionHistory X Y h hS
local notation "EXY" => auxiliaryUnionBaseComponentEquiv X Y h hS
local notation "Q" => auxiliaryHistoryExpandedFootprint

/-- Both input expanded overlap graphs embed as disjoint summands of the
inserted history's expanded overlap graph. -/
def auxiliaryUnionExpandedGraphIso :
    (overlapGraph (Q X)).sum (overlapGraph (Q Y)) ≃g overlapGraph (Q Z) where
  toEquiv := EXY
  map_rel_iff' := by
    have hcross (a : AuxiliaryHistoryBaseComponent X) (b : AuxiliaryHistoryBaseComponent Y) :
        Disjoint (Q X a) (Q Y b) := by
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      exact Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hq⟩)
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hq'⟩)
    rintro (a | a) (b | b)
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryUnionExpandedFootprint_finset_left,
        (EXY).injective.eq_iff]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryUnionExpandedFootprint_finset_left,
        auxiliaryUnionExpandedFootprint_finset_right, hcross]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryUnionExpandedFootprint_finset_left,
        auxiliaryUnionExpandedFootprint_finset_right, fun b a => (hcross a b).symm]
    · simp [SimpleGraph.sum_adj, overlapGraph, auxiliaryUnionExpandedFootprint_finset_right,
        (EXY).injective.eq_iff]

/-- The overlap graph induced on the entire finite carrier is the original graph. -/
def overlapGraphUnivIso {A D : Type} [Fintype A] [DecidableEq A] [DecidableEq D]
    (f : A → Finset D) :
    ((overlapGraph f).induce (↑(Finset.univ : Finset A) : Set A)) ≃g overlapGraph f where
  toEquiv := Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  map_rel_iff' := by intros; rfl

/-- Graph isomorphism adapted to the carrier of the actual expanded blocks. -/
def auxiliaryUnionExpandedInducedGraphIso :
    (((overlapGraph (Q X)).induce (↑(Finset.univ : Finset (AuxiliaryHistoryBaseComponent X)) : Set _)).sum
      ((overlapGraph (Q Y)).induce (↑(Finset.univ : Finset (AuxiliaryHistoryBaseComponent Y)) : Set _))) ≃g
      (overlapGraph (Q Z)).induce (↑(Finset.univ : Finset (AuxiliaryHistoryBaseComponent Z)) : Set _) :=
  ((overlapGraphUnivIso (Q X)).sumCongr (overlapGraphUnivIso (Q Y))).trans
    ((auxiliaryUnionExpandedGraphIso X Y h hS).trans (overlapGraphUnivIso (Q Z)).symm)

/-- Include the base components of an expanded left block into the merged history. -/
def auxiliaryUnionExpandedBlock_left (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    Finset (AuxiliaryHistoryBaseComponent Z) :=
  K.map ⟨fun C => EXY (.inl C), (EXY).injective.comp Sum.inl_injective⟩

private theorem auxiliaryUnion_mixedComponent_left
    (C : ((overlapGraph (Q X)).induce
      (↑(Finset.univ : Finset (AuxiliaryHistoryBaseComponent X)) : Set _)).ConnectedComponent) :
    let e := auxiliaryUnionExpandedInducedGraphIso X Y h hS
    mixedComponent (Q Z) Finset.univ
      (e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inl C))) =
    auxiliaryUnionExpandedBlock_left X Y h hS (mixedComponent (Q X) Finset.univ C) := by
  dsimp only
  let e := auxiliaryUnionExpandedInducedGraphIso X Y h hS
  let CZ := e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inl C))
  have he : CZ.supp = (fun a => e (.inl a)) '' C.supp := sumGraphComponent_support_left e C
  ext d
  constructor
  · intro hd
    obtain ⟨hdU, hdC⟩ := (mem_mixedComponent _ _ CZ d).mp hd
    have hdS : (⟨d, hdU⟩ : ↥(Finset.univ : Finset (AuxiliaryHistoryBaseComponent Z))) ∈ CZ.supp := hdC
    obtain ⟨a, ha, hea⟩ := he ▸ hdS
    exact Finset.mem_map.mpr ⟨a.val, (mem_mixedComponent _ _ C a.val).mpr ⟨a.2, ha⟩,
      congrArg Subtype.val hea⟩
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨haU, haC⟩ := (mem_mixedComponent _ _ C a).mp ha
    have hm : e (.inl ⟨a, haU⟩) ∈ CZ.supp := he.symm ▸ (Set.mem_image_of_mem _ haC)
    exact (mem_mixedComponent _ _ CZ _).mpr ⟨(e (.inl ⟨a, haU⟩)).2, hm⟩

/-- Include the base components of an expanded right block into the merged history. -/
def auxiliaryUnionExpandedBlock_right (K : Finset (AuxiliaryHistoryBaseComponent Y)) :
    Finset (AuxiliaryHistoryBaseComponent Z) :=
  K.map ⟨fun C => EXY (.inr C), (EXY).injective.comp Sum.inr_injective⟩

private theorem auxiliaryUnion_mixedComponent_right
    (C : ((overlapGraph (Q Y)).induce
      (↑(Finset.univ : Finset (AuxiliaryHistoryBaseComponent Y)) : Set _)).ConnectedComponent) :
    let e := auxiliaryUnionExpandedInducedGraphIso X Y h hS
    mixedComponent (Q Z) Finset.univ
      (e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inr C))) =
    auxiliaryUnionExpandedBlock_right X Y h hS (mixedComponent (Q Y) Finset.univ C) := by
  dsimp only
  let e := auxiliaryUnionExpandedInducedGraphIso X Y h hS
  let CZ := e.connectedComponentEquiv (sumGraphComponentEquiv _ _ (.inr C))
  have he : CZ.supp = (fun a => e (.inr a)) '' C.supp := sumGraphComponent_support_right e C
  ext d
  constructor
  · intro hd
    obtain ⟨hdU, hdC⟩ := (mem_mixedComponent _ _ CZ d).mp hd
    have hdS : (⟨d, hdU⟩ : ↥(Finset.univ : Finset (AuxiliaryHistoryBaseComponent Z))) ∈ CZ.supp := hdC
    obtain ⟨a, ha, hea⟩ := he ▸ hdS
    exact Finset.mem_map.mpr ⟨a.val, (mem_mixedComponent _ _ C a.val).mpr ⟨a.2, ha⟩,
      congrArg Subtype.val hea⟩
  · intro hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨haU, haC⟩ := (mem_mixedComponent _ _ C a).mp ha
    have hm : e (.inr ⟨a, haU⟩) ∈ CZ.supp := he.symm ▸ (Set.mem_image_of_mem _ haC)
    exact (mem_mixedComponent _ _ CZ _).mpr ⟨(e (.inr ⟨a, haU⟩)).2, hm⟩

/-- The canonical expanded blocks of the insertion are precisely the expanded
blocks of either input, with their base-component indices transported. -/
theorem auxiliaryUnionExpandedComponents :
    auxiliaryHistoryExpandedComponents Z =
      (auxiliaryHistoryExpandedComponents X).image (auxiliaryUnionExpandedBlock_left X Y h hS) ∪
      (auxiliaryHistoryExpandedComponents Y).image (auxiliaryUnionExpandedBlock_right X Y h hS) := by
  let e := auxiliaryUnionExpandedInducedGraphIso X Y h hS
  let b := (sumGraphComponentEquiv _ _).trans e.connectedComponentEquiv
  ext K
  simp only [auxiliaryHistoryExpandedComponents, mem_mixedComponents, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨D, rfl⟩ := b.surjective C
    rcases D with D | D
    · exact Or.inl ⟨_, ⟨D, rfl⟩, (auxiliaryUnion_mixedComponent_left X Y h hS D).symm⟩
    · exact Or.inr ⟨_, ⟨D, rfl⟩, (auxiliaryUnion_mixedComponent_right X Y h hS D).symm⟩
  · rintro (⟨_, ⟨D, rfl⟩, rfl⟩ | ⟨_, ⟨D, rfl⟩, rfl⟩)
    · exact ⟨b (.inl D), auxiliaryUnion_mixedComponent_left X Y h hS D⟩
    · exact ⟨b (.inr D), auxiliaryUnion_mixedComponent_right X Y h hS D⟩

end
end TiltedIsing.Impl.Interface
