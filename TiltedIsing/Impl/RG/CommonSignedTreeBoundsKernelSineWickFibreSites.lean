-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibreCoordinates

import Mathlib.Tactic

/-! # Restoring the sites in the signed sine fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- A slope bit occupies its single moving slot. All inactive slots
are assigned `true`, the location of the unit mass of the empty
displacement. -/
@[expose] noncomputable def wickSineSlotChoice {i : Fin (r + 1)} :
    (leaf : Option (WickSineLeaf d i)) → Fin (d.words i).length → wickSineChoice leaf → Bool
  | none, _, _ => true
  | some leaf, k, b => if k = leaf.moving then b else true

/-- Restore the relative position at one child slot. This changes one
position only and keeps the complete leg label. -/
theorem wickSineRelativeEquiv_symm_word {i : Fin (r + 1)}
    (leaf : Option (WickSineLeaf d i)) (pivot : Fin (d.words i).length)
    (y : {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (leaf.elim pivot WickSineLeaf.fixed)).2 = 0} // wickSineRelativeCenter leaf y.val})
    (b : wickSineChoice leaf) (k : Fin (d.words i).length) :
    let axis := leaf.bind (fun a => if k = a.moving then some a.axis else none)
    (((wickSineRelativeEquiv leaf pivot).symm (y, b)).val.val k) =
      ((y.val.val k).1, sineWickSite axis (y.val.val k).2 (wickSineSlotChoice leaf k b)) := by
  intro axis
  cases leaf with
  | none => rfl
  | some leaf =>
    change Function.update y.val.val leaf.moving
      ((y.val.val leaf.moving).1, sineWickSite (some leaf.axis) 0 b) k = _
    by_cases hk : k = leaf.moving
    · subst k
      have hz : (y.val.val leaf.moving).2 = 0 := y.property
      simp only [Function.update_self, axis, Option.bind_some, ite_true, wickSineSlotChoice, hz]
      simp
    · simp only [Function.update_of_ne hk, axis, Option.bind_some, ite_eq_right hk,
        wickSineSlotChoice, sineWickSite, Option.elim_none]

/-- Extend the displacement choices from the children to the complete
occurrence word, using the same partition of slots as the Wick row. -/
@[expose] noncomputable def wickSineOccurrenceChoice
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (b : (i : Fin (r + 1)) → wickSineChoice (L i))
    (j : Fin (q + q + n)) : Bool :=
  let slot := d.wordSlotsEquiv.symm j
  wickSineSlotChoice (L slot.1) slot.2 (b slot.1)

/-- The occurrence choice restricts to the original bit on each moving
slot of a child word. -/
theorem wickSineOccurrenceChoice_get (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (b : (i : Fin (r + 1)) → wickSineChoice (L i))
    (i : Fin (r + 1)) (j : Fin (d.words i).length) :
    wickSineOccurrenceChoice L b ((d.words i).get j) = wickSineSlotChoice (L i) j (b i) :=
  congrArg (fun slot : Σ i : Fin (r + 1), Fin (d.words i).length =>
    wickSineSlotChoice (L slot.1) slot.2 (b slot.1))
    (d.wordSlotsEquiv.symm_apply_apply ⟨i, j⟩)

theorem wickSineOccurrenceChoice_eq_true_of_none
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (b : (i : Fin (r + 1)) → wickSineChoice (L i))
    (j : Fin (q + q + n)) (hj : wickSineAxis L j = none) :
    wickSineOccurrenceChoice L b j = true := by
  obtain ⟨⟨i,k⟩, hk⟩ := d.wordSlotsEquiv.surjective j
  change (d.words i).get k = j at hk
  rw [← hk, wickSineOccurrenceChoice_get]
  rw [← hk, wickSineAxis_get] at hj
  have hbit (leaf : Option (WickSineLeaf d i)) (bit : wickSineChoice leaf)
      (h : (leaf.bind fun a => if k = a.moving then some a.axis else none) = none) :
      wickSineSlotChoice leaf k bit = true := by
    cases leaf with
    | none => rfl
    | some leaf =>
      have hne : k ≠ leaf.moving := by
        intro he
        simp [he] at h
      simp [wickSineSlotChoice, hne]
  exact hbit (L i) (b i) hj

/-- The contracted slots recover the entire bit assignment because
retained positions have no displacement. -/
theorem wickSine_append_choice
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (b : (i : Fin (r + 1)) → wickSineChoice (L i)) :
    let B := wickSineOccurrenceChoice L b
    let u i := B (Fin.castAdd n (Fin.castAdd q i))
    let v i := B (Fin.castAdd n (Fin.natAdd q i))
    Fin.append (Fin.append u v) (fun _ : Fin n => true) = B := by
  intro B u v
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  · rw [Fin.append_right]
    exact (wickSineOccurrenceChoice_eq_true_of_none L b _ (wickSineAxis_retained L k)).symm

/-- The exact inverse spatial map agrees with the signed displacement
map of the complete Wick row. With the common anchors fixed, every
retained occurrence stays at its centered position. -/
theorem wickSineSpatialSupportEquiv_symm_sites
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (b : (i : Fin (r + 1)) → wickSineChoice (L i)) (x : {x : Fin (r + 1) → Pt // x root = 0}) :
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root (wickSinePivot L pivot)
    let z := (e.symm (fun i => (y i).val, x)).val
    let B := wickSineOccurrenceChoice L b
    let u i := B (Fin.castAdd n (Fin.castAdd q i))
    let v i := B (Fin.castAdd n (Fin.natAdd q i))
    ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val =
      wickSineDisplaced (wickSineAxis L) z u v := by
  intro e z B u v
  funext j
  obtain ⟨⟨i,k⟩, hk⟩ := d.wordSlotsEquiv.surjective j
  change (d.words i).get k = j at hk
  rw [← hk]
  let Y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d
      (wickSinePivot L pivot) :=
    fun i => ((wickSineRelativeEquiv (L i) (pivot i)).symm (y i, b i)).val
  change (e.symm (Y, x)).val ((d.words i).get k) =
    wickSineDisplaced (wickSineAxis L) z u v ((d.words i).get k)
  have hY : (e.symm (Y, x)).val ((d.words i).get k) =
      (((Y i).val k).1, ((Y i).val k).2 + x.val i) :=
    jetKernelOneStepSpatialEquiv_symm_word d root (wickSinePivot L pivot) Y x i k
  have hz : z ((d.words i).get k) = (((y i).val.val k).1, ((y i).val.val k).2 + x.val i) :=
    jetKernelOneStepSpatialEquiv_symm_word d root (wickSinePivot L pivot) (fun i => (y i).val) x i k
  rw [hY]
  have hy := wickSineRelativeEquiv_symm_word (L i) (pivot i) (y i) (b i) k
  dsimp only at hy
  dsimp only [Y]
  rw [hy]
  unfold wickSineDisplaced
  have hB : Fin.append (Fin.append u v) (fun _ : Fin n => true) = wickSineOccurrenceChoice L b :=
    wickSine_append_choice L b
  rw [hB]
  dsimp only
  rw [wickSineOccurrenceChoice_get L b i k, wickSineAxis_get L i k, hz]
  apply Prod.ext
  · rfl
  · generalize (L i).bind (fun a => if k = a.moving then some a.axis else none) = a
    cases a with
    | none => rfl
    | some a =>
      generalize wickSineSlotChoice (L i) k (b i) = bit
      cases bit <;> simp only [sineWickSite, Option.elim_some, Bool.false_eq_true,
        ite_false, ite_true] <;> abel

end Row

end TiltedIsing.Impl.RG.Packet3
