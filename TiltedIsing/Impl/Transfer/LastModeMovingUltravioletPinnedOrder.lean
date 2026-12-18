-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFibrePin
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFibrePin
import Mathlib.Tactic

/-! # Changing the order and pinned leg of a lifted ultraviolet word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Pinning a different exterior leg subtracts its period from every exterior
and input lift. The inverse adds back the period of the old pinned leg.
The equivalence also reorders the exterior word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def lastMode_ultravioletPinnedOrderEquiv
    (Γ : AddSubgroup HexCoord) {J : Type*} {k : ℕ}
    (i j : Fin k) (σ : Equiv.Perm (Fin k)) :
    ((J → Γ) × {δ : Fin k → Γ // δ i = 0}) ≃
      ((J → Γ) × {δ : Fin k → Γ // δ j = 0}) where
  toFun z :=
    (fun u => z.1 u - z.2.val (σ j),
      ⟨fun l => z.2.val (σ l) - z.2.val (σ j), sub_self _⟩)
  invFun z :=
    (fun u => z.1 u - z.2.val (σ.symm i),
      ⟨fun l => z.2.val (σ.symm l) - z.2.val (σ.symm i), sub_self _⟩)
  left_inv z := by
    apply Prod.ext
    · funext u
      simp only [Equiv.apply_symm_apply, z.2.property, zero_sub, sub_neg_eq_add,
        sub_add_cancel]
    · apply Subtype.ext
      funext l
      simp only [Equiv.apply_symm_apply, z.2.property, zero_sub, sub_neg_eq_add,
        sub_add_cancel]
  right_inv z := by
    apply Prod.ext
    · funext u
      simp only [Equiv.symm_apply_apply, z.2.property, zero_sub, sub_neg_eq_add,
        sub_add_cancel]
    · apply Subtype.ext
      funext l
      simp only [Equiv.symm_apply_apply, z.2.property, zero_sub, sub_neg_eq_add,
        sub_add_cancel]

/-- A charge-neutral period sum of ordered coefficients is alternating
even when reordering changes which leg is pinned. The joint lift
reindexing translates every input by the same period as the exterior
word. This applies before summing over canonical input tuples
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletPinnedSum_reorder
    (Γ : AddSubgroup HexCoord) {J : Type*} {k : ℕ}
    (i j : Fin k) (σ : Equiv.Perm (Fin k))
    (χ : Fin k → AddChar Γ ℂ) (hχ : ∀ t, ∏ l, χ l t = 1)
    (x : Fin k → HexCoord)
    (f g : (J → Γ) → (Fin k → HexCoord) → ℂ)
    (hshift : ∀ (t : Γ) Z u, f (fun a => Z a - t) (fun l => u l - t.val) = f Z u)
    (horder : ∀ Z u, g Z (u ∘ σ) = (σ.sign : ℂ) * f Z u) :
    (∑' z : (J → Γ) × {δ : Fin k → Γ // δ j = 0},
      (∏ l, χ (σ l) (z.2.val l)) *
        g z.1 (fun l => x (σ l) + (z.2.val l).val)) =
      (σ.sign : ℂ) *
        ∑' z : (J → Γ) × {δ : Fin k → Γ // δ i = 0},
          (∏ l, χ l (z.2.val l)) * f z.1 (fun l => x l + (z.2.val l).val) := by
  rw [← (lastMode_ultravioletPinnedOrderEquiv Γ i j σ).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro z
  let t := z.2.val (σ j)
  change (∏ l, χ (σ l) (z.2.val (σ l) - t)) *
      g (fun a => z.1 a - t) (fun l => x (σ l) + ((z.2.val (σ l) - t : Γ) : HexCoord)) = _
  have hp : (∏ l, χ (σ l) (z.2.val (σ l) - t)) = ∏ l, χ l (z.2.val l) := by
    rw [Equiv.prod_comp σ (fun l => χ l (z.2.val l - t))]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, Finset.prod_mul_distrib, hχ, mul_one]
  have hu : (fun l => x (σ l) + ((z.2.val (σ l) - t : Γ) : HexCoord)) =
      (fun l => x l + (z.2.val l).val - t.val) ∘ σ := by
    funext l
    exact (add_sub_assoc _ _ _).symm
  rw [hp, hu, horder, hshift, mul_left_comm]

/-- The signed planar fibre of a moving first-step tuple can be read
in any output order. The boundary characters still cancel after the new
first leg is pinned, and the coefficient acquires exactly the exterior
permutation sign (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedFibre_reorder
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (r : ℝ) (sites : ℕ ≃ HexCoord) (p : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (T : RGTorusShape) (y : Fin 3 → ℂ) {k : ℕ} (x : Fin k → HexCoord)
    (colour : Fin k → Bool) (i j : Fin k) (σ : Equiv.Perm (Fin k))
    (hbalanced : (Finset.univ.filter fun l => colour l = true).card =
      (Finset.univ.filter fun l => colour l = false).card) :
    let Γ := rgPeriodLattice T.basis
    let χ l := torusFirstStepImageBoundaryCharacter T y (colour l)
    let I := Fin (p.1 + 1) → Γ
    let lift (Z : I) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨p.1, fun l => firstBulkInputTranslation (Z l).val (p.2 l)⟩
    let coeff (b : Fin k → Bool) (Z : I) (u : Fin k → HexCoord) :=
      initialEndpoint_orderedSupport (movingFirstStepSignedGlobalCoefficient Q L M D member r sites (lift Z))
        (fun l => torusFirstStepImageOutputOccurrence (u l, b l))
    (∑' z : I × {δ : Fin k → Γ // δ j = 0},
      (∏ l, χ (σ l) (z.2.val l)) *
        coeff (colour ∘ σ) z.1 (fun l => x (σ l) + (z.2.val l).val)) =
    (σ.sign : ℂ) *
      ∑' z : I × {δ : Fin k → Γ // δ i = 0},
        (∏ l, χ l (z.2.val l)) * coeff colour z.1 (fun l => x l + (z.2.val l).val) := by
  intro Γ χ I lift coeff
  apply lastMode_ultravioletPinnedSum_reorder Γ i j σ χ
    (lastMode_movingBoundaryCharacters_prod_eq_one T y colour hbalanced)
  · intro t Z u
    let v l := torusFirstStepImageOutputOccurrence (u l, colour l)
    have hv : FirstTreePhysicalSupport (Finset.univ.image v) := by
      intro a ha
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ha
      cases h : colour l <;>
        simp [v, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, h]
    have hword : (fun l => torusFirstStepImageOutputOccurrence (u l - t.val, colour l)) =
        firstBulkFieldTranslation (-t.val) ∘ v := by
      funext l
      apply Prod.ext
      · rfl
      · exact selectedPatchFourierCoord_neg_add (u l) (-t.val)
    have hlift : lift (fun a => Z a - t) = firstBulkTupleTranslation (-t.val) (lift Z) := by
      apply congrArg (Sigma.mk p.1)
      funext a
      change (firstBulkTranslatePattern ((Z a - t : Γ)).val (p.2 a).1, (p.2 a).2) =
        (firstBulkTranslatePattern (-t.val) (firstBulkTranslatePattern (Z a).val (p.2 a).1), (p.2 a).2)
      rw [translatePattern_add]
      rfl
    change initialEndpoint_orderedSupport
      (movingFirstStepSignedGlobalCoefficient Q L M D member r sites (lift (fun a => Z a - t)))
      (fun l => torusFirstStepImageOutputOccurrence (u l - t.val, colour l)) = _
    rw [hlift, hword]
    have himage (a : Fin k → FieldOccurrence) :
        @Finset.image (Fin k) FieldOccurrence
          (fun x y => LinearOrder.toDecidableEq x y) a Finset.univ = Finset.univ.image a := by
      ext w
      simp only [Finset.mem_image]
    simpa only [coeff, initialEndpoint_orderedSupport, himage, v] using
      lastMode_movingPlanarOrderedCoefficient_translate Q L M D member r sites (-t.val) (lift Z) v hv
  · intro Z u
    exact initialEndpoint_orderedSupport_reindex
      (movingFirstStepSignedGlobalCoefficient Q L M D member r sites (lift Z))
      (fun l => torusFirstStepImageOutputOccurrence (u l, colour l)) σ

end TiltedIsing.Impl.Transfer
