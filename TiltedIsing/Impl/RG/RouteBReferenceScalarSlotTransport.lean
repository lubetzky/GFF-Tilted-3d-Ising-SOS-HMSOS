-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceSlots
public import TiltedIsing.Impl.Reference.PlaneTransfer

/-! # Field and source slot transport for the signed scalar Fourier comparison -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Relabelling a scalar datum preserves the local ordinal of every field
in the complete incoming vertex word. -/
theorem packet9RouteB_vacuumWord_slots_of_relabel {m N : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (A : GaussianOccurrenceFamily (Fin (d.r+1)) N)
    (e : Fin (d.q+d.q+0) ≃ Fin N)
    (he : selectedPlaneOccurrenceFamily d = firstTreeOccurrenceRelabel A e)
    (i : Fin (d.r+1)) :
    ∃ w : Fin (d.fields i) ≃ Fin (A.words i).length,
      ∀ k, (A.words i).get (w k) = e (slotEnum d.q 0 (d.pick.symm ⟨i,k⟩)) := by
  have h := routeBSelectedPlaneFamily_words d i
  rw [he] at h
  change (A.words i).map e.symm = _ at h
  have h' := congrArg (List.map e) h
  simp only [List.map_map, List.map_ofFn, Function.comp_def, Equiv.apply_symm_apply] at h'
  change List.map id (A.words i) = _ at h'
  rw [List.map_id] at h'
  rw [h']
  exact ⟨finCongr List.length_ofFn.symm, fun k => by simp only [finCongr_apply, List.get_ofFn,
    Fin.cast_cast, Fin.cast_eq_self]⟩

/-- The momentum on a plane source slot is the momentum of the very same
ordered source in the lattice child allocation. -/
theorem packet9RouteB_vacuumSourceMomentum_eq_allocated
    {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (σ : Equiv.Perm (Fin d.q)) (p : Fin d.q → ReferenceSamplingPlane)
    (η : Fin m → ReferenceSamplingPlane) (v : Fin (d.r+1)) :
    let owner (k : Fin m) := (d.sourceSlots k).1
    ∃ h : d.sources v = (item5AllocationSlots owner v).length,
      ∀ k : Fin (d.sources v),
        planeLegMomentum d.pick d.sourceSlots σ p (Sum.elim Fin.elim0 η) v (.inr k) =
          η (item5AllocationSlotsEquiv owner v (Fin.cast h k)).val := by
  classical
  intro owner
  let e : Fin (d.sources v) ≃ {l : Fin m // owner l = v} :=
    Equiv.ofBijective (fun k => ⟨d.sourceSlots.symm ⟨v,k⟩, by simp [owner]⟩) (by
      constructor
      · intro x y h
        exact eq_of_heq (Sigma.mk.inj_iff.mp (d.sourceSlots.symm.injective
          (congrArg Subtype.val h))).2
      · intro l
        rcases hl : d.sourceSlots l.val with ⟨i,k⟩
        have hi : i = v := by simpa only [owner, hl] using l.property
        subst i
        exact ⟨k,Subtype.ext (d.sourceSlots.symm_apply_eq.mpr hl.symm)⟩)
  let a := item5AllocationSlotsEquiv owner v
  have h : d.sources v = (item5AllocationSlots owner v).length := by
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
  let t (k : Fin (d.sources v)) := Fin.cast h.symm (a.symm (e k))
  have ht : StrictMono t := by
    intro x y hxy
    apply (Fin.cast_lt_cast h.symm).mpr
    apply hMono.lt_iff_lt.mp
    simpa only [Equiv.apply_symm_apply] using (show (e x).val < (e y).val from d.sourceSlots_ordered v hxy)
  refine ⟨h, fun k => ?_⟩
  have hk := congrArg (fun x => a (Fin.cast h x)) (ht.apply_eq (x := k))
  have hid : (a (Fin.cast h k)).val = d.sourceSlots.symm ⟨v,k⟩ := by
    change (a (Fin.cast h k)).val = (e k).val
    simpa only [t, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] using
      congrArg Subtype.val hk.symm
  change (∑ l : Fin m, if d.sourceSlots l = ⟨v,k⟩ then η l else 0) = _
  rw [show (item5AllocationSlotsEquiv owner v (Fin.cast h k)).val =
    d.sourceSlots.symm ⟨v,k⟩ from hid]
  have hSlot (l : Fin m) : d.sourceSlots l = ⟨v,k⟩ ↔ l = d.sourceSlots.symm ⟨v,k⟩ :=
    d.sourceSlots.eq_symm_apply.symm
  simp only [hSlot, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
