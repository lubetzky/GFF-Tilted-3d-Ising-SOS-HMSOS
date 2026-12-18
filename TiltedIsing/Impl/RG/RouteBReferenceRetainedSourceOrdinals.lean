-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarSlotTransport
import Mathlib.Tactic

/-! # Ordered source ordinals of a retained allocation -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The source slots of a retained plane allocation have the same within-owner order as the
lattice allocation list. The identification preserves the original ordinal even when several
source colours or momenta coincide. -/
theorem routeB_retainedSourceOrdinals
    {r m : ℕ} {src : Fin (r+1) → ℕ} (slot : Fin m ≃ Σ v, Fin (src v))
    (hslot : ∀ v, StrictMono (fun k => slot.symm ⟨v,k⟩)) (v : Fin (r+1)) :
    let owner (l : Fin m) := (slot l).1
    ∃ h : src v = (item5AllocationSlots owner v).length,
      ∀ k : Fin (src v), slot.symm ⟨v,k⟩ =
        (item5AllocationSlotsEquiv owner v (Fin.cast h k)).val := by
  classical
  intro owner
  let e : Fin (src v) ≃ {l : Fin m // owner l = v} :=
    Equiv.ofBijective (fun k => ⟨slot.symm ⟨v,k⟩, by simp [owner]⟩) (by
      constructor
      · intro x y h
        exact eq_of_heq (Sigma.mk.inj_iff.mp (slot.symm.injective (congrArg Subtype.val h))).2
      · intro l
        rcases hl : slot l.val with ⟨i,k⟩
        have hi : i = v := by simpa only [owner, hl] using l.property
        subst i
        exact ⟨k, Subtype.ext (slot.symm_apply_eq.mpr hl.symm)⟩)
  let a := item5AllocationSlotsEquiv owner v
  have h : src v = (item5AllocationSlots owner v).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (e.trans a.symm)
  have hMono : StrictMono (fun k => (a k).val) := by
    intro x y hxy
    have hL : (item5AllocationSlots owner v).Pairwise (fun a b => a.val < b.val) := by
      unfold item5AllocationSlots
      refine (List.sortedLT_finRange m).pairwise.filterMap _ ?_
      intro a b hab c hc d hd
      by_cases ha : owner a = v <;> by_cases hb : owner b = v <;>
        simp only [ha,hb,dite_true,dite_false,Option.some.injEq,reduceCtorEq] at hc hd
      rw [← hc, ← hd]
      exact hab
    exact hL.rel_get_of_lt hxy
  let t (k : Fin (src v)) := Fin.cast h.symm (a.symm (e k))
  have ht : StrictMono t := by
    intro x y hxy
    apply (Fin.cast_lt_cast h.symm).mpr
    apply hMono.lt_iff_lt.mp
    simpa only [Equiv.apply_symm_apply] using (show (e x).val < (e y).val from hslot v hxy)
  refine ⟨h, fun k => ?_⟩
  have hk := congrArg (fun x => a (Fin.cast h x)) (ht.apply_eq (x := k))
  change (e k).val = (a (Fin.cast h k)).val
  simpa only [t, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] using congrArg Subtype.val hk

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
