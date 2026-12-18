-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLineRouting
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Algebra.CharP.Two

/-! # Antiperiodicity from the actual Wick vertex words

Each even vertex counts all of its internal and retained occurrences.
Odd doubled momenta give the same parity for either orientation of a
leg. The occurrence partition therefore supplies the modulo-two
vertex conditions for the integer routing used in GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem wick_vertex_occurrence_count_mod_two {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q+q+n)) (heven : ∀ v, Even (a.words v).length)
    (v : Fin s) :
    (∑ i, if a.owner i = v then (1 : ZMod 2) else 0) = 0 := by
  let F (i : Fin (q+q+n)) : ZMod 2 := if a.owner i = v then 1 else 0
  have hv (u : Fin s) :
      (∑ j : Fin (a.words u).length, F ((a.words u).get j)) =
        if u = v then ((a.words u).length : ZMod 2) else 0 := by
    calc
      _ = ∑ _ : Fin (a.words u).length, if u = v then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [F]
        rw [a.support u _ (List.get_mem _ _)]
      _ = _ := by split_ifs <;> simp
  change ∑ j, F j = 0
  rw [← jetKernelOneStep_sum_occurrences a F]
  simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ite_true, (heven v).natCast_zmod_two]

private theorem wick_charge_mod_two {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q+q+n)) (heven : ∀ v, Even (a.words v).length)
    (σ : Equiv.Perm (Fin q)) (p : Fin n → ℤ) (hp : ∀ i, Odd (p i)) (v : Fin s) :
    ((∑ j, if a.owner (Fin.natAdd (q+q) j) = v then p j else 0 : ℤ) : ZMod 2) =
      wickLineDivergence a.blackVertex a.whiteVertex σ (fun _ => (1 : ZMod 2)) v := by
  let b (i : Fin q) : ZMod 2 := if a.blackVertex i = v then 1 else 0
  let w (i : Fin q) : ZMod 2 := if a.whiteVertex i = v then 1 else 0
  let e (i : Fin n) : ZMod 2 := if a.owner (Fin.natAdd (q+q) i) = v then 1 else 0
  have hall := wick_vertex_occurrence_count_mod_two a heven v
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hall
  change (∑ j, b j) + (∑ j, w j) + (∑ j, e j) = 0 at hall
  have hσ : ∑ i, b (σ i) = ∑ i, b i := Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hd := CharTwo.neg_eq ((∑ j, b j) + (∑ j, w j))
  have hE : (∑ j, e j) = (∑ j, b j) + (∑ j, w j) := by
    exact (eq_neg_of_add_eq_zero_right hall).trans hd
  have he (j : Fin n) :
      ((if a.owner (Fin.natAdd (q+q) j) = v then p j else 0 : ℤ) : ZMod 2) = e j := by
    dsimp only [e]
    split_ifs
    · exact (hp j).intCast_zmod_two
    · exact Int.cast_zero
  simp only [Int.cast_sum, he]
  rw [hE, wickLineDivergence, Finset.sum_sub_distrib, CharTwo.sub_eq_add]
  change _ = (∑ j, b (σ j)) + ∑ j, w j
  rw [hσ]

/-- Every connected pairing of the actual even vertex words admits
an antiperiodic routing. The only charge data are the signed retained
momenta; internal momentum cancellation is enforced at each vertex.
This applies to the balanced occurrence family of each Wick term. -/
theorem exists_wickAntiperiodicPlaneRouting_of_even_words {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q+q+n)) (heven : ∀ v, Even (a.words v).length)
    (σ : Equiv.Perm (Fin q)) (root : Fin s)
    (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).Connected) :
    ∃ e : ({v : Fin s // v ≠ root} ⊕ Fin (q+1-Fintype.card (Fin s))) ≃ Fin q,
      ∀ (p : Fin n → ℤ × ℤ), (∑ j, p j = 0) → (∀ j, Odd (p j).1 ∧ Odd (p j).2) →
        ∀ m : Fin (q+1-Fintype.card (Fin s)) → ℤ × ℤ,
          (∀ j, Odd (m j).1 ∧ Odd (m j).2) →
          ∃! P : Fin q → ℤ × ℤ,
            (∀ v, wickLineDivergence a.blackVertex a.whiteVertex σ P v =
              ∑ j, if a.owner (Fin.natAdd (q+q) j) = v then p j else 0) ∧
            (∀ j, P (e (.inr j)) = m j) ∧ (∀ i, Odd (P i).1 ∧ Odd (P i).2) := by
  classical
  obtain ⟨e,he⟩ := exists_wickAntiperiodicPlaneRouting a.blackVertex a.whiteVertex σ root hc
  refine ⟨e,?_⟩
  intro p hp hodd m hm
  let b (v : Fin s) := ∑ j, if a.owner (Fin.natAdd (q+q) j) = v then p j else 0
  have hb : ∑ v, b v = 0 := by
    unfold b
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hp
  have hc' (v : Fin s) :
      ((b v).1 : ZMod 2) = wickLineDivergence a.blackVertex a.whiteVertex σ (fun _ => 1) v ∧
      ((b v).2 : ZMod 2) = wickLineDivergence a.blackVertex a.whiteVertex σ (fun _ => 1) v := by
    constructor
    · change (((AddMonoidHom.fst ℤ ℤ) (b v) : ℤ) : ZMod 2) = _
      simp only [b, map_sum, apply_ite, map_zero]
      exact wick_charge_mod_two a heven σ (fun j => (p j).1) (fun j => (hodd j).1) v
    · change (((AddMonoidHom.snd ℤ ℤ) (b v) : ℤ) : ZMod 2) = _
      simp only [b, map_sum, apply_ite, map_zero]
      exact wick_charge_mod_two a heven σ (fun j => (p j).2) (fun j => (hodd j).2) v
  simpa only [funext_iff] using he b hb hc' m hm

end TiltedIsing.Impl.Reference.GMT20Parameters
