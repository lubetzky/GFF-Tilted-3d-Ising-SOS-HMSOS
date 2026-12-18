-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFamilyMatch
import Mathlib.Order.WellFounded

/-! # Uniqueness of the ordered fast cuts in a retained-subset fibre -/

public section

open Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

private theorem permutation_eq_one_of_sorted {q N : ℕ}
    (f : Fin q → Fin N) (p : Equiv.Perm (Fin q)) (hf : StrictMono f)
    (hp : StrictMono (f ∘ p)) : p = 1 := by
  have hRange : range (f ∘ p) = range f := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i, by simp⟩
  have h := (hp.range_inj_of_wellFoundedLT hf).mp hRange
  exact Equiv.ext fun i => hf.injective (congrFun h i)

/-- Two occurrence enumerations with the same role partition and the
same ascending order on each fast cut differ by a unique permutation
of the retained fields. -/
theorem finiteWindowOrderedCuts_exteriorFibre
    {X : Type*} {q n N : ℕ} (ι : X ↪ Fin N)
    (P Q : Fin q ⊕ (Fin q ⊕ Fin n) ≃ X)
    (hRole : ∀ i, blockKind (P.symm (Q i)) = blockKind i)
    (hPb : StrictMono (fun i => ι (P (.inl i))))
    (hPw : StrictMono (fun i => ι (P (.inr (.inl i)))))
    (hQb : StrictMono (fun i => ι (Q (.inl i))))
    (hQw : StrictMono (fun i => ι (Q (.inr (.inl i))))) :
    ∃! p : Equiv.Perm (Fin n), Q = (blockPerm 1 1 p).trans P := by
  obtain ⟨b,w,p,h⟩ := exists_blockPerm (Q.trans P.symm) hRole
  have hPick (i : Fin q ⊕ (Fin q ⊕ Fin n)) : Q i = P (blockPerm b w p i) := by
    have hi := congrArg (fun z : Equiv.Perm (Fin q ⊕ (Fin q ⊕ Fin n)) => P (z i)) h
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hi
  have hb : b = 1 := by
    refine permutation_eq_one_of_sorted (fun i => ι (P (.inl i))) b hPb ?_
    have heq : (fun i => ι (Q (.inl i))) =
        (fun i => ι (P (.inl i))) ∘ b := funext fun i => by
      rw [hPick, blockPerm_inl]
      rfl
    exact heq ▸ hQb
  have hw : w = 1 := by
    refine permutation_eq_one_of_sorted (fun i => ι (P (.inr (.inl i)))) w hPw ?_
    have heq : (fun i => ι (Q (.inr (.inl i)))) =
        (fun i => ι (P (.inr (.inl i)))) ∘ w := funext fun i => by
      rw [hPick, blockPerm_inr_inl]
      rfl
    exact heq ▸ hQw
  subst b
  subst w
  have hEq : Q = (blockPerm 1 1 p).trans P := Equiv.ext hPick
  refine ⟨p, hEq, fun k hk => Equiv.ext fun i => ?_⟩
  have hi := congrArg
    (fun J : Fin q ⊕ (Fin q ⊕ Fin n) ≃ X => J (.inr (.inr i))) (hk.symm.trans hEq)
  have hinj := P.injective hi
  exact Sum.inr_injective (Sum.inr_injective hinj)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
