-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic

/-! # Signed fast contraction on alternating retained tests -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem printedContractSelection_permute_output {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) (F : PlaneSlot degree → PlaneField)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (π : Equiv.Perm (Fin (2 * (d + 1)))) :
    printedContractSelection C (π.toEmbedding.trans e) R.toMultilinearMap F =
      printedContractSelection C e R.toMultilinearMap F := by
  let D := selectionDatum e
  have hf := planeInternalSlots_permute_output D π
  have hs := planeExternalSign_permute_output D π
  change planeInternalSlots (selectionDatum (π.toEmbedding.trans e)) = planeInternalSlots D at hf
  change planeExternalSign (selectionDatum (π.toEmbedding.trans e)) =
    ((π.sign : ℤ) : ℂ) * planeExternalSign D at hs
  simp only [printedContractSelection_apply]
  change (if (planeInternalSlots (selectionDatum (π.toEmbedding.trans e))).isEmpty then 0 else
    planeExternalSign (selectionDatum (π.toEmbedding.trans e)) *
      planeGroupedConnectedPfaffian C Sigma.fst
        (planeInternalSlots (selectionDatum (π.toEmbedding.trans e))) F *
      R ((F ∘ e) ∘ π)) =
    if (planeInternalSlots D).isEmpty then 0 else
      planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) F *
        R (F ∘ e)
  rw [hf, hs, R.map_perm]
  split_ifs
  · rfl
  · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
    let t : ℂ := ((π.sign : ℤ) : ℂ)
    have ht : t * t = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [t, h]
    let Y := planeExternalSign D
    let Z := planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) F
    let v := R (F ∘ e)
    change t * Y * Z * (t * v) = Y * Z * v
    calc
      _ = (t * t) * (Y * Z * v) := by ring
      _ = _ := by rw [ht, one_mul]

private theorem fastResponseMap_eq_ordered {s d : ℕ}
    (j : ℕ) (z : ℝ) (degree : Fin (s + 1) → ℕ)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) (F : PlaneSlot degree → PlaneField) :
    fastResponseMap j z degree R.toMultilinearMap F =
      ((s + 1).factorial : ℂ)⁻¹ * ((2 * (d + 1)).factorial : ℂ)⁻¹ *
        ∑ e, printedContractSelection (dressedLine j z) e R.toMultilinearMap F := by
  classical
  let idx := fun b : PlaneSlot degree => (planeSlots degree).idxOf b
  have hidx : Function.Injective idx := fun b _ h => (List.idxOf_inj (planeSlots_mem b)).mp h
  let slotOrder : LinearOrder (PlaneSlot degree) := LinearOrder.lift' idx hidx
  let g (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    printedContractSelection (dressedLine j z) e R.toMultilinearMap F
  have h := sum_embeddings_eq_factorial_sum_increasing g
    (fun e π => printedContractSelection_permute_output _ R F e π)
  have hn : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [fastResponseMap, smul_apply, _root_.sum_apply, smul_eq_mul]
  rw [show (∑ e, g e) = ((2 * (d + 1)).factorial : ℂ) *
      ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
        StrictMono fun i => idx (e i)), g e from h, mul_assoc,
    ← mul_assoc (((2 * (d + 1)).factorial : ℂ)⁻¹), inv_mul_cancel₀ hn, one_mul]

private theorem printedContractSelection_permute_input_at {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (C : Leg → Leg → ℂ)
    (hC : ∀ u v, C u v = -C v u)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (u : PlaneSlot degree → Leg) (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    let p := Equiv.sigmaCongrRight σ
    printedContractSelection C e R (fun b => planeFieldAt (u (p b))) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
        printedContractSelection C (e.trans p.toEmbedding) R (fun b => planeFieldAt (u b)) := by
  intro p
  let D := planeTopContourWick (u ∘ p, e)
  let E := planeWickDatumPermute D σ
  let w := planeTopContourOutput (u ∘ p, e)
  have hD : planeDatumLeg D w = u ∘ p :=
    planeTopContourWick_restore (u ∘ p, e)
  have hE : planeDatumLeg E w = u := by
    funext b
    obtain ⟨a, rfl⟩ := p.surjective b
    simpa only [hD, Function.comp_apply] using planeDatumLeg_permute D σ w a
  have hlen (A : PlaneWickDatum (s + 1) d) (hA : A.degree = degree) :
      (planeInternalSlots A).length + 2 * (d + 1) = 2 * (∑ i, (degree i + 1)) := by
    have h := selection_fast_length A.external
    change (planeInternalSlots A).length + 2 * (d + 1) =
      2 * (∑ i, (A.degree i + 1)) at h
    simpa only [hA] using h
  have hempty : (planeInternalSlots D).isEmpty = (planeInternalSlots E).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero,
      Nat.add_right_cancel ((hlen D rfl).trans (hlen E rfl).symm)]
  have h_eval (A : PlaneWickDatum (s + 1) d) :
      printedContractSelection C A.external R (fun b => planeFieldAt (planeDatumLeg A w b)) =
        if (planeInternalSlots A).isEmpty then 0 else
          (planeExternalSign A * planeConnectedPfaffian C A w) *
            R (fun i => planeFieldAt (w i)) := by
    simp only [printedContractSelection_apply]
    change (if (planeInternalSlots A).isEmpty then 0 else
      planeExternalSign A * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A)
        (fun b => planeFieldAt (planeDatumLeg A w b)) *
        R (fun i => planeFieldAt (planeDatumLeg A w (A.external i)))) = _
    rw [planeGroupedConnectedPfaffian_at]
    simp only [planeDatumLeg_external]
  have hd := h_eval D
  have he := h_eval E
  simp only [hD] at hd
  simp only [hE] at he
  change printedContractSelection C D.external R (fun b => planeFieldAt ((u ∘ p) b)) = _
  rw [hd, ← show E.external = e.trans p.toEmbedding from rfl, he, hempty]
  split_ifs
  · simp
  · rw [planeSignedConnectedPfaffian_permute D σ w C hC, mul_assoc]

private theorem fastResponseMap_permute {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {degree : Fin (s + 1) → ℕ}
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (F : PlaneSlot degree → PlaneField) (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
    let p := Equiv.sigmaCongrRight σ
    fastResponseMap j z degree R.toMultilinearMap (F ∘ p) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) * fastResponseMap j z degree R.toMultilinearMap F := by
  classical
  intro p
  let T := fastResponseMap j z degree R.toMultilinearMap
  let a : ℂ := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  suffices h : T.domDomCongr p = a • T from
    congrArg (fun M : MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ => M F) h
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  change T (fun b => planeFieldAt (u (p b))) = a * T (fun b => planeFieldAt (u b))
  have hC : ∀ g h, dressedLine j z g h = -dressedLine j z h g :=
    planeCovariance_skew_of_norm_lt_one j hz
  simp only [T, fastResponseMap_eq_ordered]
  have he (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
      printedContractSelection (dressedLine j z) e R.toMultilinearMap
          (fun b => planeFieldAt (u (p b))) =
        a * printedContractSelection (dressedLine j z) (e.trans p.toEmbedding) R.toMultilinearMap
          (fun b => planeFieldAt (u b)) :=
    printedContractSelection_permute_input_at _ hC R.toMultilinearMap u σ e
  simp_rw [he]
  rw [← Finset.mul_sum, mul_left_comm]
  apply congrArg (a * ·)
  apply congrArg ((((s + 1).factorial : ℂ)⁻¹ * ((2 * (d + 1)).factorial : ℂ)⁻¹) * ·)
  let π : Equiv.Perm (Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    ⟨fun e => e.trans p.toEmbedding, fun e => e.trans p.symm.toEmbedding,
      fun e => Function.Embedding.ext fun _ => p.symm_apply_apply _,
      fun e => Function.Embedding.ext fun _ => p.apply_symm_apply _⟩
  exact Fintype.sum_equiv π _ _ fun _ => rfl

/-- With an alternating retained test, the full fast selection sum is
alternating in any one child's fields. The other children stay fixed. -/
noncomputable def printedFastAlternatingChildResponse {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {degree : Fin (s + 1) → ℕ}
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField) :
    PlaneField [⋀^Fin (2 * (degree i + 1))]→ₗ[ℂ] ℂ where
  toMultilinearMap :=
    ((fastResponseMap j z degree R.toMultilinearMap).domDomRestrict
      (fun b => b.1 = i) (fun b => F b.val)).domDomCongr (childSlotEquiv degree i)
  map_eq_zero_of_eq' := by
    classical
    intro V a b hab hne
    let σ : ∀ k : Fin (s + 1), Equiv.Perm (Fin (2 * (degree k + 1))) :=
      Function.update (fun _ => 1) i (Equiv.swap a b)
    let W (c : PlaneSlot degree) := if h : c.1 = i then V (h ▸ c.2) else F c
    change fastResponseMap j z degree R.toMultilinearMap W = 0
    have he : W ∘ Equiv.sigmaCongrRight σ = W := by
      funext c
      rcases c with ⟨k, t⟩
      by_cases hk : k = i
      · subst k
        have hslot : (Equiv.sigmaCongrRight σ) ⟨i, t⟩ =
            (⟨i, σ i t⟩ : PlaneSlot degree) := rfl
        change W ((Equiv.sigmaCongrRight σ) ⟨i, t⟩) = W ⟨i, t⟩
        rw [hslot]
        simp only [W, dite_true]
        simp only [σ, Function.update_self]
        by_cases ha : t = a
        · subst t
          simpa only [Equiv.swap_apply_left] using hab.symm
        by_cases hb : t = b
        · subst t
          simpa only [Equiv.swap_apply_right] using hab
        rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      · simp [W, σ, hk]
    have hs : (∏ k, (((σ k).sign : ℤ) : ℂ)) = -1 := by
      rw [Finset.prod_eq_single i]
      · simp [σ, Equiv.Perm.sign_swap hne]
      · intro k _ hk
        simp [σ, Function.update_of_ne hk]
      · simp
    have h := fastResponseMap_permute j z hz R W σ
    dsimp only at h
    rw [he, hs, neg_one_mul] at h
    linear_combination h / 2

private theorem printedFastAlternatingChildResponse_apply {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) {degree : Fin (s + 1) → ℕ}
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField)
    (V : Fin (2 * (degree i + 1)) → PlaneField) :
    printedFastAlternatingChildResponse j z hz R i F V =
      fastResponseMap j z degree R.toMultilinearMap
        (fun b => if h : b.1 = i then V (h ▸ b.2) else F b) := rfl

end TiltedIsing.Impl.Reference.GMT17Printed
