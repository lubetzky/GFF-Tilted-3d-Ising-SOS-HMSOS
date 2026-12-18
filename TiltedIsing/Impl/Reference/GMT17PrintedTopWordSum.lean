-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import Mathlib.Tactic

/-! # Finite coefficient extraction at fixed top placements

The output-degree filter in the word polynomial leaves precisely the
selected fast words. The selection normalization can therefore be
applied before taking any placement sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_map_filterMap {α β : Type*} (l : List α) (f : α → Option β)
    (g : β → ℂ) :
    ((l.filterMap f).map g).sum = (l.map fun x => (f x).elim 0 g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x <;> simp [h, ih]

private theorem selection_fast_length {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).length +
      2 * (d + 1) = 2 * (∑ i, (degree i + 1)) := by
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let E := List.Nodup.getEquivOfForallMemList (planeSlots degree) (planeSlots_nodup degree)
    (fun b => planeSlots_mem b)
  have hlen := Fintype.card_congr E
  rw [Fintype.card_fin, Fintype.card_sigma] at hlen
  simp only [Fintype.card_fin, ← Finset.mul_sum] at hlen
  have h := (planeSlots_perm_selected D).length_eq
  rw [hlen, List.length_append, List.length_ofFn] at h
  simpa only [add_comm] using h.symm

/-- At fixed child words, the fast part of (6.58), pp. 58–59,
is the sum over all ordered output embeddings with the two factorials.
The first factorial comes from the exponential expansion and the
second comes from averaging the outgoing exterior coefficient. -/
theorem contractFastWords_symbol_top {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    (contractFastWords 0 0 M).symbol d c k =
      ((s + 1).factorial : ℂ)⁻¹ * (((2 * (d + 1)).factorial : ℂ)⁻¹) *
        (∏ i, (M i).2.weight) * ∑ e, topSelectionSymbol field e c k := by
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
        planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast field *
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
          (∏ i, (M i).2.weight) * topSelectionSymbol field e c k := by
      simp only [term, topSelectionSymbol, m]
      split_ifs <;> simp only [Option.elim, eval, dite_eq_ite, ite_true, mul_zero]
      ring
    change (∑ e ∈ choices m, (term m e).elim 0 eval) = _
    simp only [he, ← Finset.mul_sum]
    rw [show (∑ e ∈ choices m, topSelectionSymbol field e c k) =
        (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, topSelectionSymbol field e c k from
      topSelectionSymbol_sum_increasing field c k]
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
    have hr : (∑ e, topSelectionSymbol field e c k) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have h := selection_fast_length e
      have he :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).length = 0 :=
        by change _ + 2 * (d + 1) = 2 * bound at h; omega
      have hempty :
          (planeInternalSlots (⟨degree, e, fun _ => (0, 0)⟩ : PlaneWickDatum (s + 1) d)).isEmpty = true :=
        by rw [List.length_eq_zero_iff.mp he]; rfl
      simp only [topSelectionSymbol, hempty, ite_true]
    rw [hr, mul_zero]

/-- Each bare child in (6.58), p. 58, supplies exactly one phased
monomial. There is a single joint choice of these child words. -/
theorem contractFastChildren_singletons (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) :
    contractFastChildren j z (fun i => [M i]) = contractFastWords j z M := by
  classical
  unfold contractFastChildren
  let zeroChoice : ∀ i, Fin ([M i] : TreeWords).length := fun _ => 0
  have hu : (Finset.univ : Finset (∀ i, Fin ([M i] : TreeWords).length)) = {zeroChoice} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Subsingleton.elim (α := Fin 1) (k i) (zeroChoice i)
  rw [hu, Finset.toList_singleton]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1

end TiltedIsing.Impl.Reference.GMT17Printed
