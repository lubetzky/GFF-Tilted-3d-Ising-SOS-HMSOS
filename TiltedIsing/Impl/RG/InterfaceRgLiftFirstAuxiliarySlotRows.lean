-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedOwnerMasks
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorOldIncidences
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRowIndices

/-! # Individual straight rows of the revised owner footprints -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

section Slot

variable {L : Type} [AddCommGroup L] (G : L →+ Cube) (i : Fin 3)
local notation "oldIndex" => fun q => cylVerticalFaceIndex (cylRotOrbitEquiv G i q)
local notation "newIndex" => cylLiftFirstFaceIndex G i

private theorem liftFirst_eq_index_of_rotated_eq (q r : CylOrientedFace G)
    (h : oldIndex q = oldIndex r) : newIndex q = newIndex r := by
  obtain ⟨⟨q, j⟩, b⟩ := q
  obtain ⟨⟨r, k⟩, a⟩ := r
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
  change cylVerticalFaceIndex (cylOrientedFace (cylRot i G) ((axisRotateCube i x, axisRotateDirection i j), b)) =
    cylVerticalFaceIndex (cylOrientedFace (cylRot i G) ((axisRotateCube i y, axisRotateDirection i k), a)) at h
  rw [cylVerticalFaceIndex_mk, cylVerticalFaceIndex_mk] at h
  change ((QuotientAddGroup.mk (axisProjection i x) : CylAxisSquareTorus G i), j) =
    (QuotientAddGroup.mk (axisProjection i y), k)
  have hs := congrArg Prod.fst h
  have hn : axisRotateDirection i j = axisRotateDirection i k := congrArg Prod.snd h
  exact Prod.ext hs ((axisRotateDirectionEquiv i).injective hn)

private theorem liftFirst_image_subset_induced (σ : Cube → Bool) (D : Set (CylAxisSquareTorus G i)) :
    cylOrientedFace G '' cylLiftFirstFaces G i σ D ⊆
      cylOrientedFace G '' axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift G i D)) := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨r, _, h⟩ := Set.mem_iUnion₂.mp hf
  have hsub := nbhd2_mono_of_subset
    (D := cylLiftedSupportComponent G i D r) (E := cylAxisSupportLift G i D) (fun _ h => h.1)
  exact ⟨f, ⟨h.1, hsub h.2.1, hsub h.2.2⟩, rfl⟩

private theorem liftFirst_image_mem_of_selected_index (σ : Cube → Bool) (hσ : CylPeriodic G σ)
    (D : Set (CylAxisSquareTorus G i)) (q r : CylOrientedFace G)
    (hq : q ∈ cylOrientedFace G '' cylLiftFirstFaces G i σ D)
    (hr : r ∈ cylOrientedFace G '' orientedReferenceFaces σ)
    (he : newIndex q = newIndex r) :
    r ∈ cylOrientedFace G '' cylLiftFirstFaces G i σ D := by
  obtain ⟨f, hf, rfl⟩ := hq
  obtain ⟨a, ha, hf⟩ := Set.mem_iUnion₂.mp hf
  have hread := cylLiftFirstComponentFaces_image_eq_faceIndices G i σ hσ D a
  have hs : cylOrientedFace G f ∈ cylOrientedFace G '' cylLiftFirstComponentFaces G i σ D a :=
    ⟨f, hf, rfl⟩
  rw [hread] at hs
  have hh : r ∈ cylOrientedFace G '' cylLiftFirstComponentFaces G i σ D a := by
    rw [hread]
    exact ⟨hr, he ▸ hs.2⟩
  obtain ⟨g, hg, rfl⟩ := hh
  exact ⟨g, Set.mem_iUnion₂.mpr ⟨a, ha, hg⟩, rfl⟩

private theorem liftFirst_retainedSlot_eq_induced
    (σ φ : Cube → Bool) (hσ : CylPeriodic G σ) (D : Set (CylAxisSquareTorus G i))
    {J : Type} (idx : CylOrientedFace G → J)
    (hidx : ∀ q r, idx q = idx r → newIndex q = newIndex r) (j : J) :
    let V := (cylOrientedFace G '' cylLiftFirstFaces G i σ D) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ)
    let V' := (cylOrientedFace G '' axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift G i D))) ∩
      (cylOrientedFace G '' orientedReferenceFaces φ)
    {q ∈ V | idx q = j}.Nonempty →
      {q ∈ V | idx q = j} = {q ∈ V' | idx q = j} := by
  intro V V' h
  obtain ⟨q, hq, hj⟩ := h
  ext r
  constructor
  · rintro ⟨⟨hr, hp⟩, hj'⟩
    exact ⟨⟨liftFirst_image_subset_induced G i σ D hr, hp⟩, hj'⟩
  · rintro ⟨⟨hr, hp⟩, hj'⟩
    have hrs : r ∈ cylOrientedFace G '' orientedReferenceFaces σ := by
      obtain ⟨f, hf, rfl⟩ := hr
      exact ⟨f, hf.1, rfl⟩
    exact ⟨⟨liftFirst_image_mem_of_selected_index G i σ hσ D q r hq.1 hrs
      (hidx q r (hj.trans hj'.symm)), hp⟩, hj'⟩

end Slot

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "G" => auxiliaryPeriodMap S

private theorem image_footprint_inter_self (i : Fin 3) (ρ : Cube → Bool) (V : Set Square) :
    (cylOrientedFace G '' axisReferenceFootprint i ρ V) ∩ (cylOrientedFace G '' orientedReferenceFaces ρ) =
      cylOrientedFace G '' axisReferenceFootprint i ρ V :=
  Set.inter_eq_left.mpr (Set.image_mono (fun _ h => h.1))

/-- Every selected revised retained slot is the complete old single-slot
row. The test of which slots are selected uses the revised footprint and
can discard an entire seam wall (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirst_retainedOwnerSlot_eq_of_nonempty
    (d : AuxiliaryLiftFirstRawOwner X) (j : AuxiliaryOldOwnerSlot X d) :
    let V := {q ∈ auxiliaryLiftFirstRetainedOwnerFaces X d | auxiliaryOldOwnerSlot X d q = j}
    V.Nonempty → V = {q ∈ auxiliaryOldOwnerFaces X d | auxiliaryOldOwnerSlot X d q = j} := by
  rcases d with (d | d) | d
  · have hh := liftFirst_retainedSlot_eq_induced G 0 (auxiliaryReference S) (auxiliaryReference S)
      (auxiliaryReference_periodic S) d.val.support
      (auxiliaryOldOwnerSlot X (.inl (.inl d))) (liftFirst_eq_index_of_rotated_eq G 0) j
    simpa only [auxiliaryLiftFirstRetainedOwnerFaces, auxiliaryLiftFirstRawOwnerFaces,
      auxiliaryOldOwnerFaces, Sum.elim_inl, auxiliaryOldOwnerSlot,
      cylLiftFirstHistoryOuterFootprint, cylHistoryOuterFootprint, image_footprint_inter_self] using hh
  · have hh := liftFirst_retainedSlot_eq_induced G 1 X.history.lower.intermediate (auxiliaryReference S)
      X.history.lower.intermediatePeriodic.1 d.val.support
      (auxiliaryOldOwnerSlot X (.inl (.inr d))) (liftFirst_eq_index_of_rotated_eq G 1) j
    simpa only [auxiliaryLiftFirstRetainedOwnerFaces, auxiliaryLiftFirstRawOwnerFaces,
      auxiliaryOldOwnerFaces, Sum.elim_inl, Sum.elim_inr, auxiliaryOldOwnerSlot,
      cylLiftFirstHistoryInnerFootprint, cylHistoryInnerFootprint, ← liftFirst_cylFace_image_inter_reference
        (auxiliaryReference_periodic S)] using hh
  · change CylAxisSquareTorus G 2 × Fin 3 at j
    have hh := liftFirst_retainedSlot_eq_induced G 2 (auxiliaryReference S) (auxiliaryReference S)
      (auxiliaryReference_periodic S) d.val.support
      (auxiliaryOldOwnerSlot X (.inr d)) (fun _ _ he => he) j
    simpa only [auxiliaryLiftFirstRetainedOwnerFaces, auxiliaryLiftFirstRawOwnerFaces,
      auxiliaryOldOwnerFaces, Sum.elim_inr, auxiliaryOldOwnerSlot, cylLiftFirstInterfaceBaseAssignedFootprint,
      cylInterfaceBaseAssignedFootprint, Sum.elim_inr, image_footprint_inter_self] using hh

/-- A revised retained slot is a dot or a complete straight row, with its
original contact enumeration and projected tile codes. -/
theorem auxiliaryLiftFirst_retainedOwnerSlot_dot_or_row {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (Y : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (d : AuxiliaryLiftFirstRawOwner Y) (j : AuxiliaryOldOwnerSlot Y d) :
    let S := U.sectorEquiv s
    let V := {q ∈ auxiliaryLiftFirstRetainedOwnerFaces Y d | auxiliaryOldOwnerSlot Y d q = j}
    (auxiliaryOldIncidenceContact U s '' V).Subsingleton ∨
      ∃ (J : StraightRow) (f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference S))),
        auxiliaryOldIncidenceContact U s '' V = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) := by
  intro S V
  by_cases h : V.Nonempty
  · have he : V = {q ∈ auxiliaryOldOwnerFaces Y d | auxiliaryOldOwnerSlot Y d q = j} :=
      auxiliaryLiftFirst_retainedOwnerSlot_eq_of_nonempty Y d j h
    rw [he]
    exact auxiliaryHistory_oldIncidence_dot_or_row U s Y d j
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty]
    exact Set.subsingleton_empty

end TiltedIsing.Impl.RG
