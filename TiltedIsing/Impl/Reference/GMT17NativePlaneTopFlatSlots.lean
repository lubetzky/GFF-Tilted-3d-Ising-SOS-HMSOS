-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import Mathlib.Tactic

/-! # The canonical shuffle on consecutive finite indices -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The fast slots in their original order, in consecutive finite indices. -/
def planeTopFlatFast {k n : ℕ} (e : Fin k → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j => !(List.ofFn e).contains j

/-- Integer shuffle coefficient on consecutive finite indices. -/
def planeTopFlatSign {k n : ℕ} (e : Fin k → Fin n) : ℤ :=
  let word := List.ofFn e ++ planeTopFlatFast e
  (-1) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ word.idxOf p.2 < word.idxOf p.1).card

private theorem idxOf_map_of_nodup {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {l : List α} (hn : l.Nodup) {b : α} (hb : b ∈ l) :
    (l.map e).idxOf (e b) = l.idxOf b := by
  have hi : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hget : l[l.idxOf b] = b := List.getElem_idxOf hi
  have hmap : (l.map e).Nodup := hn.map e.injective
  have hlen : l.idxOf b < (l.map e).length := by simpa using hi
  have hm : (l.map e)[l.idxOf b] = e b := by simp [hget]
  rw [← hm]
  exact hmap.idxOf_getElem _ hlen

/-- Flattening the incoming word preserves the fast complement and its order. -/
theorem planeInternalSlots_map_flat {s m n : ℕ} (D : PlaneWickDatum s m)
    (E : PlaneSlot D.degree ≃ Fin n)
    (hE : (planeSlots D.degree).map E = List.finRange n) :
    (planeInternalSlots D).map E = planeTopFlatFast (E ∘ D.external) := by
  classical
  rw [planeTopFlatFast, ← hE, List.filter_map, planeInternalSlots]
  apply congrArg (List.map E)
  apply List.filter_congr
  intro j _
  change decide (j ∉ Set.range D.external) = !(List.ofFn (E ∘ D.external)).contains (E j)
  have he : E j ∈ List.ofFn (E ∘ D.external) ↔ j ∈ Set.range D.external := by
    simp only [List.mem_ofFn, Function.comp_apply, Equiv.apply_eq_iff_eq, Set.mem_range]
  rw [List.contains_eq_mem]
  by_cases h : j ∈ Set.range D.external
  · rw [decide_eq_true (he.mpr h)]
    exact decide_eq_false (not_not_intro h)
  · rw [decide_eq_false (fun hm => h (he.mp hm))]
    exact decide_eq_true h

/-- Flattening the incoming word preserves the inversion count in the
external shuffle sign, with the fast complement in its original order. -/
theorem planeExternalSign_eq_flat {s m n : ℕ} (D : PlaneWickDatum s m)
    (E : PlaneSlot D.degree ≃ Fin n)
    (hE : (planeSlots D.degree).map E = List.finRange n) :
    planeExternalSign D = (planeTopFlatSign (E ∘ D.external) : ℂ) := by
  classical
  let l := planeSlots D.degree
  let k := List.ofFn (fun i => D.external i) ++ planeInternalSlots D
  let f := List.ofFn (E ∘ D.external) ++ planeTopFlatFast (E ∘ D.external)
  have hk : k.map E = f := by
    simp only [k, f, List.map_append, List.map_ofFn, planeInternalSlots_map_flat D E hE]
  have hperm : l.Perm k := planeSlots_perm_selected D
  have hl (b : PlaneSlot D.degree) : l.idxOf b = (E b).val := by
    rw [← idxOf_map_of_nodup E (planeSlots_nodup _) (planeSlots_mem b)]
    change ((planeSlots D.degree).map E).idxOf (E b) = _
    rw [hE, List.idxOf_finRange]
  have hf (b : PlaneSlot D.degree) : k.idxOf b = f.idxOf (E b) := by
    rw [← idxOf_map_of_nodup E (hperm.nodup_iff.mp (planeSlots_nodup _))
      (hperm.mem_iff.mp (planeSlots_mem b)), hk]
  let L := Finset.univ.filter fun p : PlaneSlot D.degree × PlaneSlot D.degree =>
    l.idxOf p.1 < l.idxOf p.2 ∧ k.idxOf p.2 < k.idxOf p.1
  let R := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ f.idxOf p.2 < f.idxOf p.1
  have heq : L.map (E.prodCongr E).toEmbedding = R := by
    ext p
    obtain ⟨⟨a, b⟩, rfl⟩ := (E.prodCongr E).surjective p
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R, hl, hf,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Fin.lt_def]
  have hc : L.card = R.card := (Finset.card_map _).symm.trans (congrArg Finset.card heq)
  change (-1 : ℂ) ^ L.card = (((-1 : ℤ) ^ R.card : ℤ) : ℂ)
  rw [hc, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The ordered fields and the ordered fast complement together form
a bijection onto all incoming slots. -/
noncomputable def planeTopSplitSlots {s m n : ℕ} (D : PlaneWickDatum s m)
    (h : (planeInternalSlots D).length = n) :
    Fin (2 * (m + 1)) ⊕ Fin n ≃ PlaneSlot D.degree :=
  let l := List.ofFn (fun i => D.external i) ++ planeInternalSlots D
  let hp : (planeSlots D.degree).Perm l := planeSlots_perm_selected D
  (finSumFinEquiv.trans (finCongr (by simp only [l, List.length_append, List.length_ofFn, h]))).trans
    (List.Nodup.getEquivOfForallMemList l
      (hp.nodup_iff.mp (planeSlots_nodup D.degree))
      (fun b => hp.mem_iff.mp (planeSlots_mem b)))

/-- The splitting equivalence restricts to the given outgoing embedding. -/
theorem planeTopSplitSlots_inl {s m n : ℕ} (D : PlaneWickDatum s m)
    (h : (planeInternalSlots D).length = n) (i : Fin (2 * (m + 1))) :
    planeTopSplitSlots D h (.inl i) = D.external i := by
  change (List.ofFn (fun j => D.external j) ++ planeInternalSlots D)[i.val] = D.external i
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem_ofFn]

/-- The splitting equivalence restricts to the original fast list. -/
theorem planeTopSplitSlots_inr {s m n : ℕ} (D : PlaneWickDatum s m)
    (h : (planeInternalSlots D).length = n) (i : Fin n) :
    planeTopSplitSlots D h (.inr i) = (planeInternalSlots D).get (Fin.cast h.symm i) := by
  have hi := i.isLt
  have hj : 2 * (m + 1) + i.val <
      ((List.ofFn (fun j => D.external j)) ++ planeInternalSlots D).length := by
    simp only [List.length_append, List.length_ofFn, h]
    omega
  change (List.ofFn (fun j => D.external j) ++ planeInternalSlots D)[2 * (m + 1) + i.val]'hj = _
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.get_eq_getElem, Fin.val_cast]

end TiltedIsing.Impl.Reference.GMT17Native
