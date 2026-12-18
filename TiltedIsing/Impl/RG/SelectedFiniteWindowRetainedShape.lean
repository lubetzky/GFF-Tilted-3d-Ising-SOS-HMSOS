-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.Reference.PlaneSubsetWords
public import TiltedIsing.Impl.Reference.PlaneRelabel
import TiltedIsing.Impl.Reference.PlaneLatticeFamily
import Mathlib.Data.Fintype.Sort

/-! # Ordering the fast cuts of a positive retained subset -/

public section

open Function Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- Sorting the image of a cut enumeration gives a permutation of the
original cut slots. No change is made to any vertex or retained slot. -/
noncomputable def finiteWindowOrderCut {q N : ℕ} (e : Fin q → Fin N)
    (he : Injective e) : Equiv.Perm (Fin q) := by
  classical
  let rangeEquiv := Equiv.ofInjective e he
  let order := Fintype.orderIsoFinOfCardEq (range e)
    ((Fintype.card_congr rangeEquiv).symm.trans (Fintype.card_fin q))
  exact order.toEquiv.trans rangeEquiv.symm

theorem finiteWindowOrderCut_strictMono {q N : ℕ} (e : Fin q → Fin N)
    (he : Injective e) : StrictMono (e ∘ finiteWindowOrderCut e he) := by
  classical
  let rangeEquiv := Equiv.ofInjective e he
  let order := Fintype.orderIsoFinOfCardEq (range e)
    ((Fintype.card_congr rangeEquiv).symm.trans (Fintype.card_fin q))
  have heval (i : Fin q) : e (finiteWindowOrderCut e he i) = (order i).val :=
    congrArg Subtype.val (rangeEquiv.apply_symm_apply (order i))
  intro i k hik
  simp only [Function.comp_apply, heval]
  exact order.strictMono hik

/-- The black and white sorts are computed from the same positive
retained subset used by the multilinear receiving coordinate. -/
@[expose] noncomputable def finiteWindowRetainedCutPerms
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) :
    Equiv.Perm (Fin K.pairs) × Equiv.Perm (Fin K.pairs) :=
  (finiteWindowOrderCut (fun i => jetKernelOneStepInputEnum f (K.pick (.inl i)))
      ((jetKernelOneStepInputEnum f).injective.comp (K.pick.injective.comp Sum.inl_injective)),
    finiteWindowOrderCut (fun i => jetKernelOneStepInputEnum f (K.pick (.inr (.inl i))))
      ((jetKernelOneStepInputEnum f).injective.comp (K.pick.injective.comp
        (Sum.inr_injective.comp Sum.inl_injective))))

/-- A retained subset supplies a legal positive occurrence shape for
each exterior permutation. The contractions retain their vertices and
the source allocation retains its given ordered fibres. -/
@[expose] noncomputable def finiteWindowRetainedShape
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (p : Equiv.Perm (Fin K.degree)) :
    SelectedPlaneShape (m := m)
      (fun l => let a := K.pick (.inr (.inr (p l))); legs a.1 a.2) := by
  let e := finiteWindowRetainedCutPerms K
  let pick := relabelPick K.pick e.1 e.2 p
  exact
    { r := r
      fields := f
      fields_even := hf
      fields_positive := hp
      sources := src
      legs := legs
      q := K.pairs
      pick := pick
      sourceSlots := keep
      sourceSlots_ordered := hkeep
      black := fun l => K.colour_black (e.1 l)
      white := fun l => K.colour_white (e.2 l)
      black_ordered := by
        change StrictMono ((fun i => jetKernelOneStepInputEnum f (K.pick (.inl i))) ∘ e.1)
        exact finiteWindowOrderCut_strictMono _ _
      white_ordered := by
        change StrictMono ((fun i => jetKernelOneStepInputEnum f (K.pick (.inr (.inl i)))) ∘ e.2)
        exact finiteWindowOrderCut_strictMono _ _
      output := fun _ => rfl }

/-- The family of the sorted occurrence shape is precisely the
block relabelling of the family used by the retained subset. -/
theorem finiteWindowRetainedShape_family_eq
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (p : Equiv.Perm (Fin K.degree)) :
    selectedPlaneOccurrenceFamily (finiteWindowRetainedShape hf hp legs K keep hkeep p) =
      relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
        (finiteWindowRetainedCutPerms K).2 p := by
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  let e : Fin (K.pairs + K.pairs + K.degree) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots f)) :=
    firstTreeBalancedRoleEnum K.role K.balanced
  let E := jetKernelOneStepInputEnum f
  let F := jetKernelOneStepInputFamily f
  let s := slotEnum K.pairs K.degree
  have hpick : K.pick = s.trans (e.trans E.symm) :=
    centeredProjectedWickSlot_eq _ K.placement K.balanced
  have he : ((s.symm.trans (relabelPick K.pick b w p)).trans E) =
      (slotPerm b w p).trans e := by
    apply Equiv.ext
    intro x
    obtain ⟨y, rfl⟩ := s.surjective x
    change E (relabelPick K.pick b w p (s.symm (s y))) = e (slotPerm b w p (s y))
    rw [Equiv.symm_apply_apply, slotPerm_slotEnum]
    change E (K.pick (blockPerm b w p y)) = e (s (blockPerm b w p y))
    rw [hpick]
    exact E.apply_symm_apply _
  change firstTreeOccurrenceRelabel F ((s.symm.trans (relabelPick K.pick b w p)).trans E) =
    firstTreeOccurrenceRelabel (firstTreeOccurrenceRelabel F e) (slotPerm b w p)
  rw [he]
  apply GaussianOccurrenceFamily.ext_words_owner
  · funext i
    change (F.words i).map ((slotPerm b w p).trans e).symm =
      ((F.words i).map e.symm).map (slotPerm b w p).symm
    rw [List.map_map] <;> rfl
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
