-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set

/-! # Recover the ordered field and source fibres of a scalar occurrence shape -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG

/-- A scalar shape exhausts the original field occurrences of each
Wick orientation, with the orientation's inherited field order. -/
@[expose] noncomputable def selectedP180ScalarFieldFibre
    (d : SelectedP180ScalarShape) (b : Bool) :
    let enum := jetKernelOneStepInputEnum d.fields
    Fin d.q ≃o {k : Fin (Fintype.card (Σ i, Fin (d.fields i))) //
      (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = b} := by
  classical
  intro enum
  let P (k : Fin (Fintype.card (Σ i, Fin (d.fields i)))) :=
    (d.legs (enum.symm k).1 (enum.symm k).2).1.2 = b
  let side (k : Fin d.q) : Fin d.q ⊕ (Fin d.q ⊕ Fin 0) :=
    if b then .inl k else .inr (.inl k)
  have hP (k : Fin d.q) : P (enum (d.pick (side k))) := by
    dsimp only [P]
    rw [enum.symm_apply_apply]
    cases b
    · exact d.white k
    · exact d.black k
  let F (k : Fin d.q) : {k // P k} := ⟨enum (d.pick (side k)),hP k⟩
  have hMono : StrictMono F := by
    intro i j hij
    change enum (d.pick (side i)) < enum (d.pick (side j))
    cases b
    · exact d.white_ordered hij
    · exact d.black_ordered hij
  have hSurj : Function.Surjective F := by
    intro k
    let p := d.pick.symm (enum.symm k.val)
    have hPick : d.pick p = enum.symm k.val := d.pick.apply_symm_apply _
    have hEnum : enum (d.pick p) = k.val := by rw [hPick, enum.apply_symm_apply]
    have hk : (d.legs (d.pick p).1 (d.pick p).2).1.2 = b := by
      rw [hPick]
      exact k.property
    rcases p with i | i | i
    · have hb : b = true := hk.symm.trans (d.black i)
      refine ⟨i, Subtype.ext ?_⟩
      simpa only [F, side, hb, ite_true] using hEnum
    · have hb : b = false := hk.symm.trans (d.white i)
      refine ⟨i, Subtype.ext ?_⟩
      simpa [F, side, hb] using hEnum
    · exact i.elim0
  exact { Equiv.ofBijective F ⟨hMono.injective,hSurj⟩ with map_rel_iff' := hMono.le_iff_le }

/-- A scalar shape orders the source indices assigned to each vertex
by their original order, including the case of two marks at one vertex. -/
@[expose] noncomputable def selectedP180ScalarSourceFibre
    (d : SelectedP180ScalarShape) (i : Fin (d.r+1)) :
    Fin (d.sources i) ≃o {l : Fin 2 // (d.sourceSlots l).1 = i} := by
  let F (k : Fin (d.sources i)) : {l : Fin 2 // (d.sourceSlots l).1 = i} :=
    ⟨d.sourceSlots.symm ⟨i,k⟩, by simp⟩
  have hMono : StrictMono F := d.sourceSlots_ordered i
  have hSurj : Function.Surjective F := by
    rintro ⟨l,hl⟩
    rcases hj : d.sourceSlots l with ⟨j,k⟩
    have hij : j = i := (congrArg Sigma.fst hj).symm.trans hl
    subst j
    exact ⟨k, Subtype.ext ((congrArg d.sourceSlots.symm hj).symm.trans
      (d.sourceSlots.symm_apply_apply l))⟩
  exact { Equiv.ofBijective F ⟨hMono.injective,hSurj⟩ with map_rel_iff' := hMono.le_iff_le }

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
