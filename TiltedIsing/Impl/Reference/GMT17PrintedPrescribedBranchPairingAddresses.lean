-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPairingSlots
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Occurrence addresses of a fixed signed pairing -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The first and second occurrences of an oriented pairing edge. -/
@[expose] def printedBranchPairingEnd {α : Type*} (e : α × α) (i : Fin 2) : α :=
  Fin.cases e.1 (fun _ => e.2) i

private theorem pairEnds_ofFn {α : Type*} {m : ℕ} (E : Fin m → α × α) :
    (List.ofFn fun i : Fin m => [ (E i).1, (E i).2 ]).flatten =
      List.ofFn (fun k : Fin (m * 2) =>
        printedBranchPairingEnd (E (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  have h (j : Fin 2) :
      finProdFinEquiv.symm ⟨i.val * 2 + j.val, by omega⟩ = (i, j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val * 2 + j.val = j.val + 2 * i.val
    omega
  simp_rw [h]
  simp [List.ofFn_succ, printedBranchPairingEnd]

/-- For any fixed signed Pfaffian term the two ends of its fast lines,
together with the selected slow slots, are a bijective enumeration of
the original parent slots. The pair orientation, rather than a sorted
edge, supplies the two fast addresses. -/
theorem printedBranchPairingOccurrences_bijective {s d : ℕ} (D : PlaneWickDatum s d)
    (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree))
    (ht : t ∈ pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)) :
    Function.Bijective
      (Sum.elim (fun e : Fin t.2.length × Fin 2 =>
        printedBranchPairingEnd (t.2.get e.1) e.2) D.external) := by
  classical
  let m := t.2.length
  let f (i : Fin (m * 2)) :=
    printedBranchPairingEnd (t.2.get (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  have hfast : List.ofFn f = t.2.flatMap (fun e => [e.1, e.2]) := by
    rw [← pairEnds_ofFn t.2.get]
    change (List.ofFn ((fun e => [e.1, e.2]) ∘ t.2.get)).flatten = _
    rw [← List.map_ofFn, List.ofFn_get]
    rfl
  let P := List.ofFn (Fin.append f D.external)
  have hList : P.Perm (planeSlots D.degree) := by
    rw [show P = List.ofFn f ++ List.ofFn D.external from List.ofFn_fin_append _ _, hfast]
    exact ((pfaffianTerms_slots_perm _ _ t ht).append_right _).trans
      (List.perm_append_comm.trans (planeSlots_perm_selected D).symm)
  have hBij : Function.Bijective (Fin.append f D.external) := by
    have hI := List.nodup_ofFn.mp (hList.nodup_iff.mpr (planeSlots_nodup D.degree))
    refine ⟨hI, fun a => ?_⟩
    exact List.mem_ofFn.mp (hList.mem_iff.mpr (planeSlots_mem a))
  let e := ((finProdFinEquiv (m := m) (n := 2)).sumCongr (Equiv.refl (Fin (2 * (d + 1))))).trans
    finSumFinEquiv
  have he : (Sum.elim (fun e : Fin t.2.length × Fin 2 =>
        printedBranchPairingEnd (t.2.get e.1) e.2) D.external) = (Fin.append f D.external) ∘ e := by
    funext i
    cases i with
    | inl i =>
      change _ = Fin.append f D.external (finSumFinEquiv (.inl (finProdFinEquiv i)))
      rw [finSumFinEquiv_apply_left, Fin.append_left]
      simp only [f, Equiv.symm_apply_apply, Sum.elim_inl]
    | inr i =>
      change _ = Fin.append f D.external (finSumFinEquiv (.inr i))
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      rfl
  rw [he]
  exact hBij.comp e.bijective

end TiltedIsing.Impl.Reference.GMT17Printed
