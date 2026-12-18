-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerMultiplicity
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints

/-! # Incidence counts on each actual auxiliary overlap block -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "R" => auxiliaryReference S

/-- Original owners of old footprint pieces, with carried outer pieces indexed
by the outer stage alone (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
abbrev AuxiliaryOldOwner := CylHistoryDefect H ⊕ ↥F

/-- The base component containing an original owner. -/
def auxiliaryOldOwnerComponent (d : AuxiliaryOldOwner X) : AuxiliaryHistoryBaseComponent X :=
  (cylInterfaceBaseOverlapGraph H F).connectedComponentMk
    (d.elim (cylInterfaceLowerBaseObject H F) Sum.inr)

/-- Each owner's excess is evaluated at its own inverse stage. -/
def auxiliaryOldOwnerExcess (d : AuxiliaryOldOwner X) : ℝ :=
  d.elim (cylHistoryDefectExcess H) (fun a =>
    (cylEnergy Pₛ a.val.configuration : ℝ) - cylEnergy Pₛ X.history.lower.finalSurface)

/-- Allocate every original owner's excess once to the actual expanded overlap
block that contains its base component (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_blockExcess_eq_ownerSum (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    (∑ B ∈ K, (cylInterfaceBaseFootprintComponents H F B).2) =
      ∑ d : AuxiliaryOldOwner X, if auxiliaryOldOwnerComponent X d ∈ K
        then auxiliaryOldOwnerExcess X d else 0 := by
  have hbase (B : AuxiliaryHistoryBaseComponent X) :
      (cylInterfaceBaseFootprintComponents H F B).2 =
        ∑ d : AuxiliaryOldOwner X, if auxiliaryOldOwnerComponent X d = B
          then auxiliaryOldOwnerExcess X d else 0 := by
    unfold cylInterfaceBaseFootprintComponents
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [auxiliaryOldOwnerComponent, auxiliaryOldOwnerExcess, Sum.elim_inl, Sum.elim_inr,
      cylInterfaceBaseObjectExcess, SimpleGraph.ConnectedComponent.mem_supp_iff]
    congr 1
    unfold cylHistoryComponentExcess
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [Fintype.sum_eq_single ((cylHistoryOverlapGraph H).connectedComponentMk d)]
    · simp only [cylInterfaceLowerBaseObject, ite_true]
      rfl
    · intro a ha
      by_cases h : (cylInterfaceBaseOverlapGraph H F).connectedComponentMk (Sum.inl a) = B
      · simp [h, Ne.symm ha]
      · simp [h]
  simp_rw [hbase]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]

/-- Original owner's old face orbits, retaining inner pieces only where they
survive on the matching reference. -/
def auxiliaryOldOwnerFaces (d : AuxiliaryOldOwner X) : Set (CylOrientedFace Pₛ) :=
  cylOrientedFace Pₛ '' (d.elim
    (fun l => l.elim (cylHistoryOuterFootprint H) (fun a =>
      cylHistoryInnerFootprint H a ∩ orientedReferenceFaces R))
    (fun a => cylInterfaceBaseAssignedFootprint H F (Sum.inr a)))

/-- The union of old faces in a block, indexed by the same owners as its
excess. This applies the original-owner footprint identity to each actual
base component. -/
theorem auxiliaryHistory_blockOldFaces_eq_ownerUnion (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    (⋃ B ∈ K, cylOrientedFace Pₛ '' (cylInterfaceBaseFootprintComponents H F B).1) =
      ⋃ d : AuxiliaryOldOwner X, ⋃ _ : auxiliaryOldOwnerComponent X d ∈ K,
        auxiliaryOldOwnerFaces X d := by
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨B, hK, ⟨r, hr, rfl⟩⟩
    rw [auxiliaryHistory_baseFootprint_eq_originalOwners X B] at hr
    rcases hr with (ho | hi) | hv
    · obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp ho
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha
      exact ⟨Sum.inl (Sum.inl a), by simpa only [auxiliaryOldOwnerComponent, Sum.elim_inl, Sum.elim_inr, ha] using hK, ⟨r, hra, rfl⟩⟩
    · obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hi
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha
      exact ⟨Sum.inl (Sum.inr a), by simpa only [auxiliaryOldOwnerComponent, Sum.elim_inl, Sum.elim_inr, ha] using hK, ⟨r, hra, rfl⟩⟩
    · obtain ⟨a, ha, hra⟩ := Set.mem_iUnion₂.mp hv
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha
      exact ⟨Sum.inr a, by simpa only [auxiliaryOldOwnerComponent, Sum.elim_inl, Sum.elim_inr, ha] using hK, ⟨r, hra, rfl⟩⟩
  · rintro ⟨d, hd, ⟨r, hr, rfl⟩⟩
    refine ⟨auxiliaryOldOwnerComponent X d, hd, ⟨r, ?_, rfl⟩⟩
    rw [auxiliaryHistory_baseFootprint_eq_originalOwners]
    rcases d with (a | a) | a
    · exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr
        ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr⟩))
    · exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr⟩)

/-- A transverse slot and face direction in the original owner's sorting frame. -/
abbrev AuxiliaryOldOwnerSlot (d : AuxiliaryOldOwner X) : Type :=
  d.elim (fun l => l.elim
    (fun _ => CylAxisSquareTorus (cylRot 0 Pₛ) 2 × Fin 3)
    (fun _ => CylAxisSquareTorus (cylRot 1 Pₛ) 2 × Fin 3))
    (fun _ => CylAxisSquareTorus Pₛ 2 × Fin 3)

/-- Read the slot of a face orbit in the owner's actual sorting frame. -/
def auxiliaryOldOwnerSlot (d : AuxiliaryOldOwner X) (q : CylOrientedFace Pₛ) :
    AuxiliaryOldOwnerSlot X d :=
  match d with
  | .inl (.inl _) => cylVerticalFaceIndex (cylRotOrbitEquiv Pₛ 0 q)
  | .inl (.inr _) => cylVerticalFaceIndex (cylRotOrbitEquiv Pₛ 1 q)
  | .inr _ => cylVerticalFaceIndex q

private theorem exists_auxiliaryOldOwnerSlotBound (d : AuxiliaryOldOwner X) :
    ∃ I : Finset (AuxiliaryOldOwnerSlot X d),
      (I.card : ℝ) ≤ 38 * auxiliaryOldOwnerExcess X d ∧
      ∀ q ∈ auxiliaryOldOwnerFaces X d, auxiliaryOldOwnerSlot X d q ∈ I := by
  rcases d with (a | a) | a
  · obtain ⟨I, hI, hfaces⟩ := auxiliaryHistory_outerFootprint_indices_energy X a
    refine ⟨I, hI, fun q hq => ?_⟩
    have hq' := Set.mem_image_of_mem (cylRotOrbitEquiv Pₛ 0) hq
    change cylRotOrbitEquiv Pₛ 0 q ∈ cylRotOrbitEquiv Pₛ 0 '' (cylOrientedFace Pₛ ''
      cylHistoryAssignedFootprint H (Sum.inl a)) at hq'
    rw [hfaces] at hq'
    exact hq'.2
  · obtain ⟨I, hI, hfaces⟩ := auxiliaryHistory_innerFootprint_indices_energy X a
    refine ⟨I, hI, fun q hq => ?_⟩
    have hq' : cylRotOrbitEquiv Pₛ 1 q ∈ cylRotOrbitEquiv Pₛ 1 '' (cylOrientedFace Pₛ ''
        cylHistoryInnerFootprint H a) :=
      Set.mem_image_of_mem _ ((Set.image_mono Set.inter_subset_left) hq)
    rw [hfaces] at hq'
    exact hq'.2
  · obtain ⟨I, hI, hfaces⟩ := auxiliaryHistory_verticalFootprint_indices_energy X a
    refine ⟨I, hI, fun q hq => ?_⟩
    change q ∈ cylOrientedFace Pₛ '' cylInterfaceBaseAssignedFootprint H F (Sum.inr a) at hq
    rw [hfaces] at hq
    exact hq.2

/-- A block's old footprint is covered by at most 38 times its own excess in
original-owner incidences. Each incidence is precisely the subset of its owner's
old faces in a single quotient slot and direction (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_blockOldIncidences (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    ∃ I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d),
      (I.card : ℝ) ≤ 38 * (∑ B ∈ K, (cylInterfaceBaseFootprintComponents H F B).2) ∧
      (⋃ B ∈ K, cylOrientedFace Pₛ '' (cylInterfaceBaseFootprintComponents H F B).1) =
        ⋃ a ∈ I, {q ∈ auxiliaryOldOwnerFaces X a.1 | auxiliaryOldOwnerSlot X a.1 q = a.2} ∧
      (∀ (d : AuxiliaryOldOwner X), auxiliaryOldOwnerComponent X d ∈ K →
        ∀ q ∈ auxiliaryOldOwnerFaces X d, ⟨d, auxiliaryOldOwnerSlot X d q⟩ ∈ I) := by
  choose J hJ hcover using exists_auxiliaryOldOwnerSlotBound X
  let active := (Finset.univ : Finset (AuxiliaryOldOwner X)).filter
    fun d => auxiliaryOldOwnerComponent X d ∈ K
  refine ⟨active.sigma J, ?_, ?_, ?_⟩
  · rw [Finset.card_sigma, Nat.cast_sum, auxiliaryHistory_blockExcess_eq_ownerSum, ← Finset.sum_filter,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => hJ d
  · rw [auxiliaryHistory_blockOldFaces_eq_ownerUnion]
    ext q
    simp only [active, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, hq⟩
      exact ⟨⟨d, auxiliaryOldOwnerSlot X d q⟩, ⟨hd, hcover d q hq⟩, hq, rfl⟩
    · rintro ⟨a, ⟨ha, _⟩, hq, _⟩
      exact ⟨a.1, ha, hq⟩

  · intro d hd q hq
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hcover d q hq⟩

private theorem auxiliaryOldOwnerFaces_card_le (q : CylOrientedFace Pₛ) :
    ((Finset.univ : Finset (AuxiliaryOldOwner X)).filter
      fun d => q ∈ auxiliaryOldOwnerFaces X d).card ≤ 75 := by
  let A := X.history.lower.outerDefects.filter fun d => q ∈ cylOrientedFace Pₛ ''
    axisReferenceFootprint 0 R (nbhd2 (cylAxisSupportLift Pₛ 0 d.support))
  let B := X.history.lower.innerDefects.attach.filter fun d => q ∈ cylOrientedFace Pₛ ''
    (cylHistoryInnerFootprint H d ∩ orientedReferenceFaces R)
  let C := X.history.verticalDefects.attach.filter fun d => q ∈ cylOrientedFace Pₛ ''
    cylInterfaceBaseAssignedFootprint H F (Sum.inr d)
  let e : AuxiliaryOldOwner X ↪ ((_ ⊕ _) ⊕ _) :=
    Function.Embedding.sumMap
      (Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.refl _))
      (Function.Embedding.refl _)
  let D := (Finset.univ : Finset (AuxiliaryOldOwner X)).filter
    fun d => q ∈ auxiliaryOldOwnerFaces X d
  have hsub : D.map e ⊆ (A.disjSum B).disjSum C := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hz
    have hq := (Finset.mem_filter.mp hd).2
    rcases d with (a | a) | a
    · apply Finset.inl_mem_disjSum.mpr
      apply Finset.inl_mem_disjSum.mpr
      exact Finset.mem_filter.mpr ⟨a.property, hq⟩
    · apply Finset.inl_mem_disjSum.mpr
      apply Finset.inr_mem_disjSum.mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hq⟩
    · apply Finset.inr_mem_disjSum.mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hq⟩
  have ha : A.card ≤ 25 := auxiliaryHistory_outerFootprint_multiplicity_le X q
  have hb : B.card ≤ 25 := auxiliaryHistory_innerRetainedFootprint_multiplicity_le X q
  have hc : C.card ≤ 25 := auxiliaryHistory_verticalFootprint_multiplicity_le X q
  have h := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_disjSum, Finset.card_disjSum] at h
  change D.card ≤ 75
  omega

/-- A face lies in at most 75 original-owner incidences. An owner can
contribute only its unique slot for that face, including on short
auxiliary tori (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_oldIncidences_multiplicity_le
    (I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d))
    (q : CylOrientedFace Pₛ) :
    (I.filter fun a => q ∈ auxiliaryOldOwnerFaces X a.1 ∧
      auxiliaryOldOwnerSlot X a.1 q = a.2).card ≤ 75 := by
  let J := I.filter fun a => q ∈ auxiliaryOldOwnerFaces X a.1 ∧
    auxiliaryOldOwnerSlot X a.1 q = a.2
  have hinj : Set.InjOn (fun a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d => a.1)
      (J : Set (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d)) := by
    intro a ha b hb hab
    rcases a with ⟨d, j⟩
    rcases b with ⟨e, k⟩
    change d = e at hab
    subst e
    have ha' := (Finset.mem_filter.mp ha).2.2
    have hb' := (Finset.mem_filter.mp hb).2.2
    exact congrArg (Sigma.mk d) (ha'.symm.trans hb')
  have hsub : J.image (fun a => a.1) ⊆ Finset.univ.filter
      (fun d => q ∈ auxiliaryOldOwnerFaces X d) := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
  exact (Finset.card_image_of_injOn hinj).symm.le.trans
    ((Finset.card_le_card hsub).trans (auxiliaryOldOwnerFaces_card_le X q))

/-- The old incidences of an actual auxiliary overlap block have total length
at most 75 times the size of its old footprint (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). Each
length counts the distinct face orbits in the corresponding incidence. -/
theorem auxiliaryHistory_blockOldIncidences_length (K : Finset (AuxiliaryHistoryBaseComponent X)) :
    ∃ I : Finset (Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d),
      ∃ W : Finset (CylOrientedFace Pₛ),
        let p := fun (a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d) q =>
          q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2
        (W : Set _) = (⋃ B ∈ K, cylOrientedFace Pₛ '' (cylInterfaceBaseFootprintComponents H F B).1) ∧
        W = I.biUnion (fun a => W.filter (p a)) ∧
        (I.card : ℝ) ≤ 38 * (∑ B ∈ K, (cylInterfaceBaseFootprintComponents H F B).2) ∧
        (∑ a ∈ I, (W.filter (p a)).card) ≤ 75 * W.card ∧
        (∀ (d : AuxiliaryOldOwner X), auxiliaryOldOwnerComponent X d ∈ K →
          ∀ q ∈ auxiliaryOldOwnerFaces X d, ⟨d, auxiliaryOldOwnerSlot X d q⟩ ∈ I) := by
  obtain ⟨I, hI, hcover, hs⟩ := auxiliaryHistory_blockOldIncidences X K
  obtain ⟨A, hA, _⟩ := auxiliary_referenceOrbitArea S
  let old : Set (CylOrientedFace Pₛ) :=
    ⋃ B ∈ K, cylOrientedFace Pₛ '' (cylInterfaceBaseFootprintComponents H F B).1
  have hold : old ⊆ (A : Set _) := by
    rintro q hq
    obtain ⟨B, _, hqB⟩ := Set.mem_iUnion₂.mp hq
    rw [hA]
    exact (Set.image_mono (cylInterfaceBaseFootprintComponents_subset H F B)) hqB
  let W := A.filter (· ∈ old)
  have hW : (W : Set _) = old := by
    ext q
    change q ∈ W ↔ q ∈ old
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hold h, h⟩⟩
  let p := fun (a : Σ d : AuxiliaryOldOwner X, AuxiliaryOldOwnerSlot X d) q =>
    q ∈ auxiliaryOldOwnerFaces X a.1 ∧ auxiliaryOldOwnerSlot X a.1 q = a.2
  refine ⟨I, W, hW, ?_, hI, ?_, hs⟩
  · ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    change q ∈ W ↔ ∃ a ∈ I, q ∈ W ∧ p a q
    constructor
    · intro hq
      have hq' : q ∈ old := hW ▸ (show q ∈ (W : Set _) from hq)
      rw [show old = _ from hcover] at hq'
      obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.mp hq'
      exact ⟨a, ha, hq, h⟩
    · rintro ⟨_, _, h, _⟩
      exact h
  · change (∑ a ∈ I, (W.filter (p a)).card) ≤ 75 * W.card
    calc
      _ = ∑ q ∈ W, (I.filter (fun a => p a q)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _ ∈ W, 75 := Finset.sum_le_sum
        fun q _ => auxiliaryHistory_oldIncidences_multiplicity_le X I q
      _ = _ := by simp [Nat.mul_comm]

end
end TiltedIsing.Impl.Interface
