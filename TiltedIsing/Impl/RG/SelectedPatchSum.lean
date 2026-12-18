-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchTranslate
import Mathlib.Tactic

/-! # Joining disjoint selected-patch supports

Finite assembly for the proof of Proposition 5.5 [`prop:fat_pattern`]: the matrix on a union of disjoint
balanced supports is block diagonal, while the Green minor remains the
actual full-lattice inverse minor. No determinant gain or coverage bound
is part of the constructed carrier.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Join disjoint balanced supports, using disjoint patch labels. The
identity complements keep their original pairings (the proof of Proposition 5.5 [`prop:fat_pattern`]). -/
@[expose] def SelectedPatchSupport.join {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j)
    (hw : ∀ i j, S.white i ≠ T.white j) : SelectedPatchSupport (n+m) (t+u) where
  black := Fin.append S.black T.black
  white := Fin.append S.white T.white
  black_injective := Fin.append_injective_iff.mpr ⟨S.black_injective,T.black_injective,hb⟩
  white_injective := Fin.append_injective_iff.mpr ⟨S.white_injective,T.white_injective,hw⟩
  patch := Fin.append (fun i => (S.patch i).map (Fin.castAdd u))
    (fun j => (T.patch j).map (Fin.natAdd t))

private theorem fin_cross_ne {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have hh := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
  omega

private theorem map_castAdd_eq {t u : ℕ} (a b : Option (Fin t)) :
    a.map (Fin.castAdd u) = b.map (Fin.castAdd u) ↔ a = b := by
  cases a <;> cases b <;> simp

private theorem map_natAdd_eq {t u : ℕ} (a b : Option (Fin u)) :
    a.map (Fin.natAdd t) = b.map (Fin.natAdd t) ↔ a = b := by
  cases a <;> cases b <;> simp

private theorem map_cross_ne {t u : ℕ} (a : Option (Fin t)) (b : Option (Fin u))
    (ha : a ≠ none) : a.map (Fin.castAdd u) ≠ b.map (Fin.natAdd t) := by
  cases a with
  | none => exact (ha rfl).elim
  | some a =>
    cases b with
    | none => simp
    | some b =>
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      omega

theorem selectedPatchMatrix_join {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j)
    (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix (S.join T hb hw) w).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (selectedPatchMatrix S w) 0 0 (selectedPatchMatrix T w) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [selectedPatchMatrix, SelectedPatchSupport.join, map_castAdd_eq]
    | inr j =>
      by_cases hi : S.patch i = none
      · simp [selectedPatchMatrix, SelectedPatchSupport.join, hi, fin_cross_ne]
      · have hh := map_cross_ne (S.patch i) (T.patch j) hi
        simp [selectedPatchMatrix, SelectedPatchSupport.join, hi, Ne.symm hh]
  | inr i =>
    cases j with
    | inl j =>
      by_cases hi : T.patch i = none
      · simp [selectedPatchMatrix, SelectedPatchSupport.join, hi, (Ne.symm (fin_cross_ne j i))]
      · have hh : (S.patch j).map (Fin.castAdd u) ≠ (T.patch i).map (Fin.natAdd t) := by
          cases hS : S.patch j with
          | none => simp [hS, hi]
          | some p => exact map_cross_ne (some p) (T.patch i) (by simp)
        simp [selectedPatchMatrix, SelectedPatchSupport.join, hi, hh]
    | inr j =>
      simp [selectedPatchMatrix, SelectedPatchSupport.join, map_natAdd_eq]

/-- Joining preserves the actual determinant product, including empty
patch families and nonempty identity complements. -/
theorem selectedPatchMatrix_join_det {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j)
    (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix (S.join T hb hw) w).det =
      (selectedPatchMatrix S w).det * (selectedPatchMatrix T w).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, selectedPatchMatrix_join,
    Matrix.det_fromBlocks_zero₂₁]

/-- Interiors in either summand remain interiors in the assembled
support; this is a geometric neighbor condition, not a size premise. -/
theorem selectedPatch_join_interior_left {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j)
    (i : Fin n) (hi : S.IsInterior i) :
    (S.join T hb hw).IsInterior (Fin.castAdd m i) := by
  refine ⟨by simpa [SelectedPatchSupport.join] using hi.1, ?_⟩
  intro r
  obtain ⟨j,hj,hcoord⟩ := hi.2 r
  refine ⟨Fin.castAdd m j, ?_, ?_⟩
  · simpa [SelectedPatchSupport.join] using congrArg (Option.map (Fin.castAdd u)) hj
  · simpa [SelectedPatchSupport.join] using hcoord

theorem selectedPatch_join_interior_right {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j)
    (i : Fin m) (hi : T.IsInterior i) :
    (S.join T hb hw).IsInterior (Fin.natAdd n i) := by
  refine ⟨by simpa [SelectedPatchSupport.join] using hi.1, ?_⟩
  intro r
  obtain ⟨j,hj,hcoord⟩ := hi.2 r
  refine ⟨Fin.natAdd n j, ?_, ?_⟩
  · simpa [SelectedPatchSupport.join] using congrArg (Option.map (Fin.natAdd t)) hj
  · simpa [SelectedPatchSupport.join] using hcoord

/-- Global noninterior rows cost at most the sum of the local losses.
In particular an unchanged complement costs exactly its cardinality. -/
theorem selectedPatch_join_residual_card_le {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j) :
    Fintype.card (S.join T hb hw).Residual ≤ Fintype.card S.Residual + Fintype.card T.Residual := by
  let f : (S.join T hb hw).Residual → S.Residual ⊕ T.Residual := fun i =>
    match h : finSumFinEquiv.symm i.val with
    | .inl j => .inl ⟨j,fun hj => i.property (by
        have he := congrArg (fun x => finSumFinEquiv x) h
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at he
        rw [he]
        exact selectedPatch_join_interior_left S T hb hw j hj)⟩
    | .inr j => .inr ⟨j,fun hj => i.property (by
        have he := congrArg (fun x => finSumFinEquiv x) h
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at he
        rw [he]
        exact selectedPatch_join_interior_right S T hb hw j hj)⟩
  have hf (i : (S.join T hb hw).Residual) :
      Sum.map Subtype.val Subtype.val (f i) = finSumFinEquiv.symm i.val := by
    dsimp [f]
    split <;> simp_all
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply finSumFinEquiv.symm.injective
    rw [← hf i, ← hf j, hij]
  simpa using Fintype.card_le_of_injective f hinj

/-- Determinant gains add when patches are joined (the proof of Proposition 5.5 [`prop:fat_pattern`]). -/
theorem selectedPatch_join_gain_of_gains {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j)
    (w : LiquidHoneycombWeights) (a b : ℝ)
    (ha : Real.exp a ≤ ‖(selectedPatchMatrix S w).det‖)
    (hb' : Real.exp b ≤ ‖(selectedPatchMatrix T w).det‖) :
    Real.exp (a+b) ≤ ‖(selectedPatchMatrix (S.join T hb hw) w).det‖ := by
  rw [selectedPatchMatrix_join_det, norm_mul, Real.exp_add]
  exact mul_le_mul ha hb' (Real.exp_pos b).le (norm_nonneg _)

end TiltedIsing.Impl.RG
