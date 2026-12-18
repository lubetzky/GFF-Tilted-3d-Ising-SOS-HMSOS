-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalBlocks
import TiltedIsing.Impl.Sos.PlanarHistoryShiftSlices

/-! # Retained slot fibres under a diagonal change of lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def shiftedPlanarIndex (v : Cube) (i : Fin 3) : Square × Fin 3 ≃ Square × Fin 3 where
  toFun a := (a.1 - axisProjection i v, a.2)
  invFun a := (a.1 + axisProjection i v, a.2)
  left_inv a := by simp
  right_inv a := by simp

private theorem shiftedPlanarRetainedSlot {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (v : Cube) :
    let E : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstPlanarOwner (H.shift v) :=
      Equiv.sumCongr (planarHistory_shift_defectEquiv v H.lower) (H.shift_verticalEquiv v)
    ∀ d j, auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (E d)
        (shiftedPlanarIndex v (auxiliaryLiftFirstPlanarOwnerDirection H d) j) =
      sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarRetainedSlot H d j := by
  intro E d j
  let i := auxiliaryLiftFirstPlanarOwnerDirection H d
  have dir : auxiliaryLiftFirstPlanarOwnerDirection (H.shift v) (E d) = i := by
    rcases d with (a|a)|a <;> rfl
  have mask : auxiliaryLiftFirstPlanarRetainedOwnerFaces (H.shift v) (E d) =
      sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarRetainedOwnerFaces H d := by
    cases d with
    | inl d =>
      have h := planarHistory_shift_coverFaces v H.lower d
      cases d <;> exact h
    | inr a => exact H.shift_assignedFootprint v (.inr a)
  ext q
  simp only [auxiliaryLiftFirstPlanarRetainedSlot, Set.mem_preimage, Set.mem_ofPred_eq, dir, mask]
  apply and_congr_right
  intro _
  change (axisProjection i q.1.1, q.1.2) = (j.1 - axisProjection i v, j.2) ↔
    (axisProjection i (q.1.1 + v), q.1.2) = j
  rcases j with ⟨p, n⟩
  rw [(axisProjection i).map_add]
  constructor
  · intro h
    have hs : q.1.2 = n := congrArg Prod.snd h
    exact Prod.ext (eq_sub_iff_add_eq.mp (congrArg Prod.fst h)) hs
  · intro h
    have hs : q.1.2 = n := congrArg Prod.snd h
    exact Prod.ext (eq_sub_iff_add_eq.mpr (congrArg Prod.fst h)) hs

private theorem shiftFace_preimage_ncard (v : Cube) (A : Set OrientedReferenceFace) :
    (sosLocalityFaceShift v ⁻¹' A).ncard = A.ncard := by
  let f := sosLocalityFaceShift v
  have h : Set.BijOn f (f ⁻¹' A) A := by
    refine ⟨fun _ h => h, f.injective.injOn, ?_⟩
    intro x hx
    exact ⟨f.symm x, by simpa only [Set.mem_preimage, f.apply_symm_apply] using hx, f.apply_symm_apply _⟩
  exact h.ncard_eq

-- Statement (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The complete long-slot carrier reindexes under an arbitrary physical
-- translation, preserving its actual face slice and projected tiles.
theorem auxiliaryLiftFirst_planarOwnerLongSlots_equiv_translate {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (v : Cube) (L : ℕ) :
    ∃ E : (Σ d : AuxiliaryLiftFirstPlanarOwner H, AuxiliaryLiftFirstPlanarOwnerLongSlots H d L) ≃
        (Σ d : AuxiliaryLiftFirstPlanarOwner (H.shift v), AuxiliaryLiftFirstPlanarOwnerLongSlots (H.shift v) d L),
      ∀ j,
        auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (E j).1 (E j).2.val =
          sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarRetainedSlot H j.1 j.2.val ∧
        (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
            auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (E j).1 (E j).2.val =
          translatedEdge (-diagProj v) '' ((fun q : OrientedReferenceFace =>
            plaquetteEdge q.1.1 q.1.2) '' auxiliaryLiftFirstPlanarRetainedSlot H j.1 j.2.val) := by
  let e := Equiv.sumCongr (planarHistory_shift_defectEquiv v H.lower) (H.shift_verticalEquiv v)
  let R (d : AuxiliaryLiftFirstPlanarOwner H) := shiftedPlanarIndex v (auxiliaryLiftFirstPlanarOwnerDirection H d)
  have hslot (d : AuxiliaryLiftFirstPlanarOwner H) (j : Square × Fin 3) :
      auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (e d) (R d j) =
        sosLocalityFaceShift v ⁻¹' auxiliaryLiftFirstPlanarRetainedSlot H d j :=
    shiftedPlanarRetainedSlot H v d j
  let slots (d : AuxiliaryLiftFirstPlanarOwner H) : AuxiliaryLiftFirstPlanarOwnerLongSlots H d L ≃
      AuxiliaryLiftFirstPlanarOwnerLongSlots (H.shift v) (e d) L :=
    (R d).subtypeEquiv (fun j => by rw [hslot, shiftFace_preimage_ncard])
  refine ⟨Equiv.sigmaCongr e slots, ?_⟩
  rintro ⟨d, j⟩
  refine ⟨hslot d j.val, ?_⟩
  let P := fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2
  change P '' auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (e d) (R d j.val) =
    translatedEdge (-diagProj v) '' (P '' auxiliaryLiftFirstPlanarRetainedSlot H d j.val)
  rw [hslot]
  have face (q : OrientedReferenceFace) :
      translatedEdge (-diagProj v) (P (sosLocalityFaceShift v q)) = P q := by
    change translatedEdge (-diagProj v) (plaquetteEdge (q.1.1 + v) q.1.2) = _
    rw [plaquetteEdge_translate]
    exact translatedEdge_inverse (diagProj v) (P q)
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨P (sosLocalityFaceShift v q), ⟨sosLocalityFaceShift v q, hq, rfl⟩, face q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨r, rfl⟩ := (sosLocalityFaceShift v).surjective q
    exact ⟨r, hq, (face r).symm⟩

/-- Diagonal reanchoring preserves the actual long-slot carrier of each
history. It transports the physical face slice and fixes its projected tiles. -/
theorem auxiliaryLiftFirst_planarOwnerLongSlots_equiv_diagonalShift {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (k : ℤ) (L : ℕ) :
    let v : Cube := (k, k, k)
    ∃ E : (Σ d : AuxiliaryLiftFirstPlanarOwner H, AuxiliaryLiftFirstPlanarOwnerLongSlots H d L) ≃
        (Σ d : AuxiliaryLiftFirstPlanarOwner (H.shift v), AuxiliaryLiftFirstPlanarOwnerLongSlots (H.shift v) d L),
      ∀ j, (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot (H.shift v) (E j).1 (E j).2.val =
        (fun q : OrientedReferenceFace => plaquetteEdge q.1.1 q.1.2) ''
          auxiliaryLiftFirstPlanarRetainedSlot H j.1 j.2.val := by
  intro v
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarOwnerLongSlots_equiv_translate H v L
  refine ⟨E, fun j => (hE j).2.trans ?_⟩
  have hz : -diagProj v = 0 := by simp [v, diagProj]
  rw [hz]
  have he : translatedEdge 0 = id := by
    funext e
    rcases e with ⟨a, b⟩
    simp [translatedEdge, translateHex]
  rw [he, Set.image_id]

end
end TiltedIsing.Impl.RG
