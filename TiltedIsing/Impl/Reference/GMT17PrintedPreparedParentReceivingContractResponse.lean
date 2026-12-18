-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Ordered responses of a finite printed contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The signed response at an original retained selection, with the
complete fast complement contracted before applying the external test. -/
noncomputable def printedContractSelection {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => 0⟩
  let S := planeInternalSlots D
  have hS : S.Nodup := (planeSlots_nodup degree).filter _
  let G (F : PlaneSlot degree → PlaneField) := planeGroupedConnectedPfaffian C Sigma.fst S F
  let A (F : PlaneSlot degree → PlaneField) := R (F ∘ e)
  let v (F : PlaneSlot degree → PlaneField) :=
    if S.isEmpty then 0 else planeExternalSign D * G F * A F
  have hG (F : PlaneSlot degree → PlaneField) (i : Fin (2 * (d + 1))) (x : PlaneField) :
      G (Function.update F (e i) x) = G F := by
    apply planeGroupedConnectedPfaffian_congr
    intro b hb
    exact Function.update_of_ne (fun h => (planeInternalSlots_mem D b).mp hb ⟨i, h.symm⟩) _ _
  have hA (F : PlaneSlot degree → PlaneField) (i : PlaneSlot degree)
      (hi : i ∉ Set.range e) (x : PlaneField) :
      A (Function.update F i x) = A F := by
    apply congrArg (fun U => R U)
    funext b
    exact Function.update_of_ne (fun h => hi ⟨b, h⟩) _ _
  have hExt (F : PlaneSlot degree → PlaneField) (i : Fin (2 * (d + 1))) (x : PlaneField) :
      (Function.update F (e i) x) ∘ e = Function.update (F ∘ e) i x := by
    funext b
    by_cases h : b = i
    · subst b
      simp
    · change Function.update F (e i) x (e b) = Function.update (F ∘ e) i x b
      rw [Function.update_of_ne (fun hh => h (e.injective hh)), Function.update_of_ne h]
      rfl
  let eqSlots : DecidableEq (PlaneSlot degree) := inferInstance
  refine ⟨v, ?_, ?_⟩
  · intro dec F i x y
    have he : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [v]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hi
        simp only [hG, A, hExt, R.map_update_add, mul_add]
      · have h := planeGroupedConnectedPfaffian_difference C Sigma.fst
          ((planeInternalSlots_mem D i).mpr hi) hS
          (F := Function.update F i x) (G := Function.update F i (x + y))
          (H := Function.update F i y)
          (by simp only [Function.update_self, add_sub_cancel_right])
          (fun b hb => by simp only [Function.update_of_ne hb, and_self])
        change G (Function.update F i x) =
          G (Function.update F i (x + y)) - G (Function.update F i y) at h
        rw [eq_add_of_sub_eq h.symm]
        simp only [hA F i hi]
        ring
  · intro dec F i a x
    have he : dec = eqSlots := Subsingleton.elim _ _
    subst dec
    simp only [v]
    split_ifs
    · simp
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hi
        simp only [hG, A, hExt, R.map_update_smul, smul_eq_mul]
        ring
      · have h := groupedPfaffian_update_smul C Sigma.fst hS
          ((planeInternalSlots_mem D i).mpr hi) F x a
        change G (Function.update F i (a • x)) = a • G (Function.update F i x) at h
        simp only [h, hA F i hi, smul_eq_mul]
        ring

theorem printedContractSelection_apply {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (F : PlaneSlot degree → PlaneField) :
    let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => 0⟩
    printedContractSelection C e R F =
      if (planeInternalSlots D).isEmpty then 0 else
        planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) F *
          R (F ∘ e) := by
  unfold printedContractSelection
  rfl

/-- The printed fast contraction uses the increasing subsequences of
the original slots. This response formula also applies to tests that
lack an alternating law. -/
theorem printedContractFastWords_response {s d : ℕ}
    (j : ℕ) (z : ℝ) (M : Fin (s + 1) → WeightedWord)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    (contractFastWords j z M).response d R =
      ((s + 1).factorial : ℂ)⁻¹ * (∏ i, (M i).2.weight) *
        ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
          StrictMono fun i => (planeSlots degree).idxOf (e i)),
            printedContractSelection (dressedLine j z) e R field := by
  classical
  let degree := fun i => (M i).1
  let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
  let bound := ∑ i, (degree i + 1)
  let term (m : Fin bound) (e : Fin (2 * ((m : ℕ) + 1)) ↪ PlaneSlot degree) :
      Option WeightedWord :=
    let D : PlaneWickDatum (s + 1) m.val := ⟨degree, e, fun _ => 0⟩
    let fast := planeInternalSlots D
    if fast.isEmpty then none else
      some ⟨m.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst fast field *
          (∏ i, (M i).2.weight), field ∘ e⟩⟩
  let choices (m : ℕ) := Finset.univ.filter
    (fun e : Fin (2 * (m + 1)) ↪ PlaneSlot degree =>
      StrictMono fun i => (planeSlots degree).idxOf (e i))
  let eval (P : WeightedWord) : ℂ :=
    if h : P.1 = d then P.2.weight * R (h ▸ P.2.field) else 0
  change (((List.finRange bound).flatMap fun m =>
    (choices m.val).toList.filterMap (term m)).map eval).sum = _
  rw [list_sum_map_flatMap]
  simp only [list_sum_map_filterMap, Finset.sum_map_toList, List.finRange, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  change (∑ m : Fin bound, ∑ e ∈ choices m.val, (term m e).elim 0 eval) = _
  have hz (m : Fin bound) (hm : m.val ≠ d) :
      (∑ e ∈ choices m.val, (term m e).elim 0 eval) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp only [term]
    split_ifs <;> simp [eval, hm]
  by_cases hd : d < bound
  · let m : Fin bound := ⟨d, hd⟩
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun i _ hi => hz i (fun h => hi (Fin.ext h)))]
    have he (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
        (term m e).elim 0 eval = ((s + 1).factorial : ℂ)⁻¹ *
          (∏ i, (M i).2.weight) * printedContractSelection (dressedLine j z) e R field := by
      simp only [term, printedContractSelection_apply, m]
      split_ifs <;> simp only [Option.elim, eval, dite_eq_ite, ite_true, mul_zero]
      ring
    simp only [he, ← Finset.mul_sum]
    rfl
  · rw [Finset.sum_eq_zero fun m _ => hz m (fun he => hd (he ▸ m.isLt))]
    suffices hR : (∑ e ∈ choices d, printedContractSelection (dressedLine j z) e R field) = 0 by
      change 0 = _ * _ * (∑ e ∈ choices d, printedContractSelection (dressedLine j z) e R field)
      rw [hR, mul_zero]
    apply Finset.sum_eq_zero
    intro e _
    let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => 0⟩
    have h := selection_fast_length e
    have he : (planeInternalSlots D).length = 0 := by
      change (planeInternalSlots D).length + 2 * (d + 1) = 2 * bound at h
      omega
    have hempty : (planeInternalSlots D).isEmpty = true := by
      rw [List.length_eq_zero_iff.mp he]
      rfl
    rw [printedContractSelection_apply]
    exact ite_eq_left hempty

/-- The physical phased translation preserves the bilinear covariance
on all finitely supported fields, for every real prescribed ratio. -/
theorem printedDressedCovariance_translate (j : ℕ) (z : ℝ) (x : Position)
    (F G : PlaneField) :
    planeFieldCovariance (dressedLine j z) (printedFieldTranslate x F) (printedFieldTranslate x G) =
      planeFieldCovariance (dressedLine j z) F G := by
  let C := planeFieldCovariance (dressedLine j z)
  let T := printedFieldTranslate x
  have he : C.compl₁₂ T T = C := by
    apply Finsupp.basisSingleOne.ext
    intro a
    apply Finsupp.basisSingleOne.ext
    intro b
    change C (T (planeFieldAt a)) (T (planeFieldAt b)) = C (planeFieldAt a) (planeFieldAt b)
    rw [show T (planeFieldAt a) = _ from printedFieldTranslate_at x a,
      show T (planeFieldAt b) = _ from printedFieldTranslate_at x b]
    simp only [C, map_smul, LinearMap.smul_apply, smul_eq_mul, planeFieldCovariance_at]
    rcases a with ⟨a, α⟩
    rcases b with ⟨b, β⟩
    by_cases h : α = β
    · subst β
      simp only [dressedLine, planeCovariance, add_sub_add_right_eq_sub, ite_true]
      rw [← mul_assoc, ← pow_two, fermiPhase_sq, one_mul]
    · simp [dressedLine, planeCovariance, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun he F) G

private theorem printedContractSelection_translate {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (j : ℕ) (z : ℝ) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (F : PlaneSlot degree → PlaneField) (x : Position) :
    printedContractSelection (dressedLine j z) e R (fun b => printedFieldTranslate x (F b)) =
      printedContractSelection (dressedLine j z) e
        (R.compLinearMap (fun _ => printedFieldTranslate x)) F := by
  have h (S : List (PlaneSlot degree)) :
      planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst S
        (fun b => printedFieldTranslate x (F b)) =
        planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst S F := by
    simp only [planeGroupedConnectedPfaffian, printedDressedCovariance_translate]
  simp only [printedContractSelection_apply, h, MultilinearMap.compLinearMap_apply]
  rfl

/-- Moving a common translation through the contraction translates just
its retained fields. The signed fast Pfaffian stays inside each selection. -/
theorem printedContractFastWords_translate_response {s d : ℕ}
    (j : ℕ) (z : ℝ) (M : Fin (s + 1) → WeightedWord) (x : Position)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (contractFastWords j z (fun i => translatePrintedWord x (M i))).response d R =
      (contractFastWords j z M).response d (R.compLinearMap (fun _ => printedFieldTranslate x)) := by
  rw [printedContractFastWords_response, printedContractFastWords_response]
  let degree := fun i => (M i).1
  let F (b : PlaneSlot degree) := (M b.1).2.field b.2
  let T := printedFieldTranslate x
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹ * (∏ i, (M i).2.weight)
  let E := Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
    StrictMono fun i => (planeSlots degree).idxOf (e i))
  change B * (∑ e ∈ E, printedContractSelection (dressedLine j z) e R (fun b => T (F b))) =
    B * (∑ e ∈ E, printedContractSelection (dressedLine j z) e (R.compLinearMap (fun _ => T)) F)
  exact congrArg (B * ·) (Finset.sum_congr rfl fun e _ =>
    printedContractSelection_translate j z e R F x)

end TiltedIsing.Impl.Reference.GMT17Printed
