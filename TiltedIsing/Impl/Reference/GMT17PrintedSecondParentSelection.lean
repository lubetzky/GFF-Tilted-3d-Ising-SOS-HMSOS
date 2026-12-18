-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Ordered fast selections at the prepared first-inner-shell parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The signed fast contraction at a fixed parent with a determinant on the retained slots. -/
noncomputable def parentSelectionSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst fast field *
      wordSymbol (field ∘ e) c k

private theorem parentSelectionSymbol_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    parentSelectionSymbol C field (σ.toEmbedding.trans e) c k = parentSelectionSymbol C field e c k := by
  let D := selectionDatum e
  have hfast := planeInternalSlots_permute_output D σ
  have hsign := planeExternalSign_permute_output D σ
  change (planeInternalSlots (selectionDatum (σ.toEmbedding.trans e))) =
    planeInternalSlots D at hfast
  change planeExternalSign (selectionDatum (σ.toEmbedding.trans e)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D at hsign
  change parentSelectionSymbol C field (σ.toEmbedding.trans e) c k =
    parentSelectionSymbol C field e c k
  unfold parentSelectionSymbol
  dsimp only
  rw [hfast, hsign, show field ∘ (σ.toEmbedding.trans e) = (field ∘ e) ∘ σ from rfl,
    wordSymbol_permute]
  split_ifs
  · rfl
  · let z : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hz : z * z = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [z, h]
    calc
      _ = (z * z) * (planeExternalSign D *
          planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) field *
          wordSymbol (field ∘ e) c k) := by ring
      _ = _ := by rw [hz, one_mul]

/-- In the fixed-placement test from (6.58), pp. 58–59, summing over
all ordered embeddings with inverse outgoing factorial gives the
same symbol as selecting each increasing slow subsequence once. -/
theorem parentSelectionSymbol_sum_increasing {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
        StrictMono fun i => (planeSlots degree).idxOf (e i)), parentSelectionSymbol C field e c k) =
      (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, parentSelectionSymbol C field e c k := by
  classical
  let idx := fun b : PlaneSlot degree => (planeSlots degree).idxOf b
  have hidx : Function.Injective idx := fun b _ h => (List.idxOf_inj (planeSlots_mem b)).mp h
  let slotOrder : LinearOrder (PlaneSlot degree) := LinearOrder.lift' idx hidx
  have h := sum_embeddings_eq_factorial_sum_increasing
    (fun e => parentSelectionSymbol C field e c k) (fun e σ => parentSelectionSymbol_permute C field e c k σ)
  have hf : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [h, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- At fixed child words, the fast part of (6.58), pp. 58–59,
is the sum over all ordered output embeddings with the two factorials.
The first factorial comes from the exponential expansion and the
second comes from averaging the outgoing exterior coefficient. -/
theorem contractFastWords_symbol_parent (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    (contractFastWords j z M).symbol d c k =
      ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
        (∏ i, (M i).2.weight) * ∑ e, parentSelectionSymbol (dressedLine j z) field e c k := by
  classical
  let degree := fun i => (M i).1
  let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
  let bound := ∑ i, (degree i + 1)
  let term (m : Fin bound) (e : Fin (2 * ((m : ℕ) + 1)) ↪ PlaneSlot degree) :
      Option (Σ d : ℕ, PlaneGroupedMonomial d) :=
    let D : PlaneWickDatum (s + 1) m.val := ⟨degree, e, fun _ => (0, 0)⟩
    let fast := planeInternalSlots D
    if fast.isEmpty then none else
      some ⟨m.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst fast field *
          (∏ i, (M i).2.weight), field ∘ e⟩⟩
  let choices (m : Fin bound) := Finset.univ.filter
    (fun e : Fin (2 * ((m : ℕ) + 1)) ↪ PlaneSlot degree =>
      StrictMono fun i => (planeSlots degree).idxOf (e i))
  let eval (P : Σ m : ℕ, PlaneGroupedMonomial m) : ℂ :=
    if h : P.1 = d then P.2.weight * wordSymbol (h ▸ P.2.field) c k else 0
  change (((List.finRange bound).flatMap fun m =>
    (choices m).toList.filterMap (term m)).map eval).sum = _
  rw [list_sum_map_flatMap]
  simp only [list_sum_map_filterMap, Finset.sum_map_toList, List.finRange, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  by_cases hd : d < bound
  · let m : Fin bound := ⟨d, hd⟩
    have hz (e : Fin bound) (hne : e ≠ m) :
        (∑ q ∈ choices e, (term e q).elim 0 eval) = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      have h : e.val ≠ d := fun h => hne (Fin.ext h)
      simp only [term]
      split_ifs <;> simp [eval, h]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) (fun e _ => hz e)]
    have he (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
        (term m e).elim 0 eval = ((s + 1).factorial : ℂ)⁻¹ *
          (∏ i, (M i).2.weight) * parentSelectionSymbol (dressedLine j z) field e c k := by
      simp only [term, parentSelectionSymbol, m]
      split_ifs <;> simp only [Option.elim, eval, dite_eq_ite, ite_true, mul_zero]
      ring
    change (∑ e ∈ choices m, (term m e).elim 0 eval) = _
    simp only [he, ← Finset.mul_sum]
    rw [show (∑ e ∈ choices m, parentSelectionSymbol (dressedLine j z) field e c k) =
        (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, parentSelectionSymbol (dressedLine j z) field e c k from
      parentSelectionSymbol_sum_increasing (dressedLine j z) field c k]
    ring
  · have hl : (∑ m : Fin bound, ∑ e ∈ choices m, (term m e).elim 0 eval) = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro e _
      have hm := m.isLt
      have hne : m.val ≠ d := by omega
      simp only [term]
      split_ifs <;> simp [eval, hne]
    rw [hl]
    have hr : (∑ e, parentSelectionSymbol (dressedLine j z) field e c k) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have h := selection_fast_length e
      have he :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).length = 0 :=
        by change _ + 2 * (d + 1) = 2 * bound at h; omega
      have hempty :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).isEmpty = true :=
        by rw [List.length_eq_zero_iff.mp he]; rfl
      simp only [parentSelectionSymbol, hempty, ite_true]
    rw [hr, mul_zero]

/-- The ordered Fourier monomial after resolving the assignment of
external packet labels to retained slots. The fast complement and its
signed connected Pfaffian remain intact. -/
noncomputable def parentOrderedSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst fast field *
      ∏ i, fieldSymbol (c i) (k i) (field (e i))

private theorem parentSelectionSymbol_eq_ordered {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    parentSelectionSymbol C field e c k =
      ∑ σ : Equiv.Perm (Fin (2 * (d + 1))),
        parentOrderedSymbol C field (σ.toEmbedding.trans e) c k := by
  classical
  let D := selectionDatum e
  have hfast (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      planeInternalSlots (selectionDatum (σ.toEmbedding.trans e)) = planeInternalSlots D :=
    planeInternalSlots_permute_output D σ
  have hsign (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      planeExternalSign (selectionDatum (σ.toEmbedding.trans e)) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D :=
    planeExternalSign_permute_output D σ
  change (if (planeInternalSlots D).isEmpty then 0 else
      planeExternalSign D * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D) field *
        wordSymbol (field ∘ e) c k) = _
  unfold parentOrderedSymbol
  change _ = ∑ σ : Equiv.Perm (Fin (2 * (d + 1))),
    if (planeInternalSlots (selectionDatum (σ.toEmbedding.trans e))).isEmpty then 0 else
      planeExternalSign (selectionDatum (σ.toEmbedding.trans e)) *
        planeGroupedConnectedPfaffian C Sigma.fst
          (planeInternalSlots (selectionDatum (σ.toEmbedding.trans e))) field *
          ∏ i, fieldSymbol (c i) (k i) (field ((σ.toEmbedding.trans e) i))
  simp only [hfast, hsign]
  split_ifs
  · exact Finset.sum_const_zero.symm
  · simp only [wordSymbol, Matrix.det_apply', Matrix.of_apply,
      Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_parentSelections_eq_ordered {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (field : PlaneSlot degree → PlaneField)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (∑ e, parentSelectionSymbol C field e c k) =
      ((2 * (d + 1)).factorial : ℂ) * ∑ e, parentOrderedSymbol C field e c k := by
  classical
  simp_rw [parentSelectionSymbol_eq_ordered C field]
  rw [Finset.sum_comm]
  have he (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
      (∑ e, parentOrderedSymbol C field (σ.toEmbedding.trans e) c k) =
        ∑ e, parentOrderedSymbol C field e c k := by
    let E : Equiv.Perm (Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
      ⟨fun e => σ.toEmbedding.trans e, fun e => σ.symm.toEmbedding.trans e,
        fun e => Function.Embedding.ext fun i => by simp,
        fun e => Function.Embedding.ext fun i => by simp⟩
    exact Fintype.sum_equiv E _ _ fun _ => rfl
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- For the prepared parent with any finite tuple of child words,
expanding the external permutation cancels the outgoing factorial.
The insertion factorial and the signed connected contraction are
the ones in (6.58), pp. 58–59. -/
theorem contractFastWords_symbol_ordered (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    (contractFastWords j z M).symbol d c k =
      ((s + 1).factorial : ℂ)⁻¹ * (∏ i, (M i).2.weight) *
        ∑ e, parentOrderedSymbol (dressedLine j z) field e c k := by
  intro degree field
  rw [contractFastWords_symbol_parent, sum_parentSelections_eq_ordered]
  have h : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  let f : ℂ := ((2 * (d + 1)).factorial : ℂ)
  let x : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let y : ℂ := ∏ i, (M i).2.weight
  let t : ℂ := ∑ e, parentOrderedSymbol (dressedLine j z) field e c k
  change x * f⁻¹ * y * (f * t) = x * y * t
  calc
    _ = (f⁻¹ * f) * (x * y * t) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h, one_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
