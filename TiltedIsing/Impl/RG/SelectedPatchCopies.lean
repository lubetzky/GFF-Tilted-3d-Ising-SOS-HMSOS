-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchSum
import Mathlib.Tactic

/-! # Finite families of translated actual entropy patches

This constructs the many-patch matrix of the proof of Proposition 5.5 [`prop:fat_pattern`]. Patch gains
multiply and the `8L` local residual budgets add. The disjointness
conditions concern physical coordinates, not determinant bounds.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

theorem selectedPatch_translated_family_injective {n t : ℕ} (b : Fin n → HexCoord)
    (hb : Function.Injective b) (a : Fin t → HexCoord)
    (hsep : ∀ p q, p ≠ q → ∀ i j, b i + a p ≠ b j + a q) :
    Function.Injective (fun ip : Fin n × Fin t => b ip.1 + a ip.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have hp : p = q := by by_contra hn; exact hsep p q hn i j h
  subst q
  exact Prod.ext (hb (add_right_cancel h)) rfl

@[simp] theorem selectedPatch_copyIndex_fst {n t : ℕ} (i : Fin n) (p : Fin t) :
    (finProdFinEquiv (i,p)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,p))

@[simp] theorem selectedPatch_copyIndex_snd {n t : ℕ} (i : Fin n) (p : Fin t) :
    (finProdFinEquiv (i,p)).modNat = p :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,p))

@[simp] theorem selectedPatch_copyIndex_reconstruct {n t : ℕ} (k : Fin (n*t)) :
    finProdFinEquiv (k.divNat,k.modNat) = k := finProdFinEquiv.apply_symm_apply k

/-- Translated copies of one balanced patch, with one label per copy.
The base support is later instantiated by the actual entropy region.
There are no identity-complement vertices in this construction. -/
@[expose] def SelectedPatchSupport.copies {n t : ℕ} (S : SelectedPatchSupport n 1)
    (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q) :
    SelectedPatchSupport (n*t) t where
  black k := S.black (finProdFinEquiv.symm k).1 + a (finProdFinEquiv.symm k).2
  white k := S.white (finProdFinEquiv.symm k).1 + a (finProdFinEquiv.symm k).2
  black_injective := (selectedPatch_translated_family_injective S.black S.black_injective a hb).comp
    finProdFinEquiv.symm.injective
  white_injective := (selectedPatch_translated_family_injective S.white S.white_injective a hw).comp
    finProdFinEquiv.symm.injective
  patch k := some (finProdFinEquiv.symm k).2

theorem selectedPatchMatrix_copies {n t : ℕ} (S : SelectedPatchSupport n 1)
    (hS : ∀ i, S.patch i = some 0) (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q)
    (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix (S.copies a hb hw) w).submatrix finProdFinEquiv finProdFinEquiv =
      Matrix.blockDiagonal (fun _ : Fin t => selectedPatchMatrix S w) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases hp : p = q
  · subst q
    simp [selectedPatchMatrix,SelectedPatchSupport.copies,hS,Matrix.blockDiagonal_apply,
      selectedPatch_edgeWeight_translate]
  · simp [selectedPatchMatrix,SelectedPatchSupport.copies,hS,Matrix.blockDiagonal_apply,
      hp,Ne.symm hp]

/-- The determinant gain on a finite family is the product of the
actual patch determinants, with no phase or positivity premise. -/
theorem selectedPatchMatrix_copies_det {n t : ℕ} (S : SelectedPatchSupport n 1)
    (hS : ∀ i, S.patch i = some 0) (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q)
    (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix (S.copies a hb hw) w).det = (selectedPatchMatrix S w).det ^ t := by
  rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv,selectedPatchMatrix_copies S hS,
    Matrix.det_blockDiagonal]
  simp

theorem selectedPatch_copies_interior {n t : ℕ} (S : SelectedPatchSupport n 1)
    (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q)
    (i : Fin n) (p : Fin t) (hi : S.IsInterior i) :
    (S.copies a hb hw).IsInterior (finProdFinEquiv (i,p)) := by
  refine ⟨by simp [SelectedPatchSupport.copies],?_⟩
  intro r
  obtain ⟨j,_,hcoord⟩ := hi.2 r
  refine ⟨finProdFinEquiv (j,p),by simp [SelectedPatchSupport.copies],?_⟩
  simpa [SelectedPatchSupport.copies,selectedPatch_neighbor_translate] using
    congrArg (fun x => x+a p) hcoord

/-- The many-patch residual minor costs at most the sum of the local
noninterior counts. The bound is proved by a physical-row injection. -/
theorem selectedPatch_copies_residual_card_le {n t : ℕ} (S : SelectedPatchSupport n 1)
    (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q) :
    Fintype.card (S.copies a hb hw).Residual ≤ Fintype.card S.Residual * t := by
  let f : (S.copies a hb hw).Residual → S.Residual × Fin t := fun i =>
    (⟨(finProdFinEquiv.symm i.val).1,fun hi => i.property (by
      simpa using selectedPatch_copies_interior S a hb hw
        (finProdFinEquiv.symm i.val).1 (finProdFinEquiv.symm i.val).2 hi)⟩,
      (finProdFinEquiv.symm i.val).2)
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg (fun z : S.Residual × Fin t => z.1.val) h)
      (congrArg (fun z : S.Residual × Fin t => z.2) h)
  simpa using Fintype.card_le_of_injective f hinj

/-- The entropy gain and the geometric local budget for the SAME
assembled matrix, before global fat-support coverage is applied. -/
theorem selectedPatchEntropyCopies_estimate_of_gain (L t : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j,
      (selectedPatchSupportOfEntropy L T).black i+a p ≠
        (selectedPatchSupportOfEntropy L T).black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j,
      (selectedPatchSupportOfEntropy L T).white i+a p ≠
        (selectedPatchSupportOfEntropy L T).white j+a q)
    (w : LiquidHoneycombWeights) (δ : ℝ)
    (hgain : Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L T) w).det‖) :
    let S := (selectedPatchSupportOfEntropy L T).copies a hb hw
    Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2*t) ≤ ‖(selectedPatchMatrix S w).det‖ ∧
    Fintype.card S.Residual ≤ 8*L*t := by
  dsimp only
  constructor
  · rw [selectedPatchMatrix_copies_det _ (fun _ => rfl),norm_pow,show Real.exp (((freeDimerPressure w-δ)*(L : ℝ)^2)*(t : ℝ)) =
      Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2)^t from by rw [mul_comm,Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hgain t
  · exact (selectedPatch_copies_residual_card_le _ a hb hw).trans
      (Nat.mul_le_mul_right t (selectedPatchSupportOfEntropy_residual_card_le L T))

end TiltedIsing.Impl.RG
