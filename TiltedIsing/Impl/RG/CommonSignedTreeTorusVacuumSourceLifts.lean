-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Common lifts of all source incidences of a vacuum contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Internal endpoint translations and relative source images with prescribed
incidence shifts. Source zero is pinned. Each incidence uses the translation
of the endpoint which owns that source. -/
abbrev VacuumSourceLifts (Γ : Type*) [AddCommGroup Γ] {r m : ℕ}
    (owner : Fin (m + 1) → Fin (r + 1)) (offset : Fin (m + 1) → Γ) :=
  {u : (Fin (r + 1) → Γ) × (Fin m → Γ) //
    ∀ j, Fin.cons (α := fun _ => Γ) 0 u.2 j - u.1 (owner j) = offset j}

/-- Reindex the independent images of the selected lines by translations of
the complete endpoint words. The source incidence constraints determine the
common translation and every relative source image. The contraction tree
retains its original line order and orientation. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def vacuumSourceLifts_equiv
    {Γ : Type*} [AddCommGroup Γ] {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (left : Fin S.toList.length → Fin (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (offset : Fin (m + 1) → Γ) :
    VacuumSourceLifts Γ owner offset ≃ (Fin S.toList.length → Γ) := by
  let E := torusFirstStep_treeLineLiftEquiv (G := Γ) S hS left owner
    (fun _ => false)
  have h (u : (Fin (r + 1) → Γ) × (Fin m → Γ)) :
      (∀ j, Fin.cons (α := fun _ => Γ) 0 u.2 j - u.1 (owner j) = offset j) ↔
        (E u).2 = offset := by
    have hv (j : Fin (m + 1)) :
        (E u).2 j = Fin.cons (α := fun _ => Γ) 0 u.2 j - u.1 (owner j) := rfl
    exact ⟨fun hu => funext fun j => (hv j).trans (hu j),
      fun hu j => (hv j).symm.trans (congrFun hu j)⟩
  let R : VacuumSourceLifts Γ owner offset ≃
      {p : (Fin S.toList.length → Γ) × (Fin (m + 1) → Γ) // p.2 = offset} :=
    E.subtypeEquiv h
  let P : {p : (Fin S.toList.length → Γ) × (Fin (m + 1) → Γ) // p.2 = offset} ≃
      (Fin S.toList.length → Γ) :=
    ⟨fun p => p.val.1, fun x => ⟨(x, offset), rfl⟩,
      fun u => Subtype.ext (Prod.ext rfl u.property.symm), fun _ => rfl⟩
  exact R.trans P

/-- A selected image is the difference of the translations of its two
original owners. All fields of one endpoint receive its single translation. -/
theorem vacuumSourceLifts_equiv_apply
    {Γ : Type*} [AddCommGroup Γ] {r m : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (left right : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(left l, right l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (owner : Fin (m + 1) → Fin (r + 1)) (offset : Fin (m + 1) → Γ)
    (u : VacuumSourceLifts Γ owner offset) (l : Fin S.toList.length) :
    vacuumSourceLifts_equiv S hS left owner offset u l = u.val.1 (left l) - u.val.1 (right l) := by
  unfold vacuumSourceLifts_equiv
  change (torusFirstStep_treeLineLiftEquiv (G := Γ) S hS left owner
    (fun _ => false) u.val).1 l = _
  rw [torusFirstStep_treeLineLiftEquiv_apply S hS left right hends]

/-- This is the relative image of any labelled source, including marks on the
root endpoint itself. For a contact allocation the translation terms cancel.
For split marks they carry the displacement on the selected contraction tree. -/
theorem vacuumSourceLifts_image_eq
    {Γ : Type*} [AddCommGroup Γ] {r m : ℕ}
    {owner : Fin (m + 1) → Fin (r + 1)} {offset : Fin (m + 1) → Γ}
    (u : VacuumSourceLifts Γ owner offset) (j : Fin (m + 1)) :
    Fin.cons (α := fun _ => Γ) 0 u.val.2 j =
      (u.val.1 (owner j) - u.val.1 (owner 0)) + (offset j - offset 0) := by
  have h0 := u.property 0
  rw [Fin.cons_zero] at h0
  rw [← u.property j, ← h0]
  abel

end TiltedIsing.Impl.RG.Packet3

