-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReanchoredFibre
import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarLift
import Mathlib.Tactic

/-! # Independence of the pinned period of the moving planar fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

private def fibrePinEquiv {I O : Type*} {Γ : Type*} [AddCommGroup Γ] (a b : O) :
    ((I → Γ) × {δ : O → Γ // δ a = 0}) ≃ ((I → Γ) × {δ : O → Γ // δ b = 0}) where
  toFun z := (fun i => z.1 i - z.2.val b, ⟨fun j => z.2.val j - z.2.val b, sub_self _⟩)
  invFun z := (fun i => z.1 i - z.2.val a, ⟨fun j => z.2.val j - z.2.val a, sub_self _⟩)
  left_inv z := by
    obtain ⟨Z, δ, hδ⟩ := z
    apply Prod.ext
    · funext i
      change Z i - δ b - (δ a - δ b) = Z i
      rw [hδ]
      abel
    · apply Subtype.ext
      funext j
      change δ j - δ b - (δ a - δ b) = δ j
      rw [hδ]
      abel
  right_inv z := by
    obtain ⟨Z, δ, hδ⟩ := z
    apply Prod.ext
    · funext i
      change Z i - δ a - (δ b - δ a) = Z i
      rw [hδ]
      abel
    · apply Subtype.ext
      funext j
      change δ j - δ a - (δ b - δ a) = δ j
      rw [hδ]
      abel

private theorem translatePattern_add (a b : HexCoord) (P : RGPlanarPattern) :
    firstBulkTranslatePattern b (firstBulkTranslatePattern a P) =
      firstBulkTranslatePattern (a + b) P := by
  apply Subtype.ext
  apply Subtype.ext
  rw [firstBulkTranslatePattern_set, firstBulkTranslatePattern_set, firstBulkTranslatePattern_set,
    Set.image_image]
  apply congrArg (fun f => f '' P.val.val)
  funext e
  rcases e with ⟨⟨x, c⟩, ⟨y, d⟩⟩
  simp only [rgTranslatePlanarEdge, translateHex, add_assoc]

/-- The boundary characters cancel on a common period shift of an exterior
word with equally many black and white occurrences (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBoundaryCharacters_prod_eq_one
    (T : RGTorusShape) (y : Fin 3 → ℂ) {n : ℕ} (colour : Fin n → Bool)
    (hbalanced : (Finset.univ.filter fun j => colour j = true).card =
      (Finset.univ.filter fun j => colour j = false).card)
    (γ : rgPeriodLattice T.basis) :
    (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) γ) = 1 := by
  let χ := (torusFirstStepOrientationCharacter y).compAddMonoidHom
    (torusFirstStepModeCoordinates.toAddMonoidHom.comp (rgPeriodLattice T.basis).subtype)
  have hne : χ γ ≠ 0 := by
    intro hz
    have h := χ.map_add_eq_mul γ (-γ)
    simp [hz] at h
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => colour j = true)]
  have hfilter : (Finset.univ.filter fun j => ¬ colour j = true) =
      (Finset.univ.filter fun j => colour j = false) := by
    ext j
    cases colour j <;> simp
  rw [hfilter]
  calc
    _ = (∏ _j ∈ Finset.univ.filter (fun j => colour j = true), (χ γ)⁻¹) *
        ∏ _j ∈ Finset.univ.filter (fun j => colour j = false), χ γ := by
      congr 1 <;> apply Finset.prod_congr rfl <;> intro j hj
      · simp [(Finset.mem_filter.mp hj).2, torusFirstStepImageBoundaryCharacter, χ,
          AddChar.map_neg_eq_inv]
      · simp [(Finset.mem_filter.mp hj).2, torusFirstStepImageBoundaryCharacter, χ]
    _ = 1 := by
      rw [Finset.prod_const, Finset.prod_const, hbalanced, ← mul_pow, inv_mul_cancel₀ hne, one_pow]

/-- A colour-balanced moving planar tuple can be summed over its input
period lifts and its exterior period lifts with any one exterior period
pinned to zero. Changing the pinned slot translates the full tuple and
output word by a common period (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedFibre_changePin
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (sites : ℕ ≃ HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (T : RGTorusShape) (y : Fin 3 → ℂ) {n : ℕ} (x : Fin n → HexCoord)
    (colour : Fin n → Bool) (a b : Fin n)
    (hbalanced : (Finset.univ.filter fun j => colour j = true).card =
      (Finset.univ.filter fun j => colour j = false).card) :
    let Γ := rgPeriodLattice T.basis
    let I := Fin (i.1 + 1) → Γ
    let v (δ : Fin n → Γ) j := torusFirstStepImageOutputOccurrence (x j + (δ j).val, colour j)
    let lift (Z : I) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => (firstBulkTranslatePattern (Z j).val (i.2 j).1, (i.2 j).2)⟩
    let term (Z : I) (δ : Fin n → Γ) :=
      (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (δ j)) *
        (initialEndpoint_orderingSign (v δ) *
          movingFirstStepSignedGlobalCoefficient Q L M D member c sites (lift Z)
            (Finset.univ.image (v δ)))
    (∑' z : I × {δ : Fin n → Γ // δ a = 0}, term z.1 z.2.val) =
      ∑' z : I × {δ : Fin n → Γ // δ b = 0}, term z.1 z.2.val := by
  intro Γ I v lift term
  rw [← (fibrePinEquiv (I := Fin (i.1 + 1)) (Γ := Γ) a b).tsum_eq]
  apply tsum_congr
  rintro ⟨Z, δ⟩
  let γ := -δ.val b
  have hphysical : FirstTreePhysicalSupport (Finset.univ.image (v δ.val)) := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    cases h : colour j <;> simp [v, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, h]
  have hword : v (fun j => δ.val j - δ.val b) =
      firstBulkFieldTranslation γ.val ∘ v δ.val := by
    funext j
    apply Prod.ext
    · rfl
    · change selectedPatchFourierCoord (-(x j + ((δ.val j - δ.val b : Γ)).val)) = _
      change selectedPatchFourierCoord (-(x j + ((δ.val j - δ.val b : Γ)).val)) =
        selectedPatchFourierCoord (-(x j + (δ.val j).val)) + firstBulkFourierShift γ.val
      rw [sub_eq_add_neg]
      change selectedPatchFourierCoord (-(x j + ((δ.val j).val + γ.val))) = _
      rw [← add_assoc, selectedPatchFourierCoord_neg_add]
  have hlift : lift (fun j => Z j - δ.val b) = firstBulkTupleTranslation γ.val (lift Z) := by
    apply congrArg (Sigma.mk i.1)
    funext j
    change (firstBulkTranslatePattern ((Z j - δ.val b : Γ)).val (i.2 j).1, (i.2 j).2) =
      (firstBulkTranslatePattern γ.val (firstBulkTranslatePattern (Z j).val (i.2 j).1), (i.2 j).2)
    rw [translatePattern_add]
    rfl
  have hχ : (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (δ.val j - δ.val b)) =
      ∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (δ.val j) := by
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    rw [lastMode_movingBoundaryCharacters_prod_eq_one T y colour hbalanced, mul_one]
  have hcoeff := lastMode_movingPlanarOrderedCoefficient_translate Q L M D member c sites γ.val
    (lift Z) (v δ.val) hphysical
  change term Z δ.val = term (fun j => Z j - δ.val b) (fun j => δ.val j - δ.val b)
  dsimp only [term]
  rw [hχ, hword, hlift, hcoeff]

end TiltedIsing.Impl.Transfer
