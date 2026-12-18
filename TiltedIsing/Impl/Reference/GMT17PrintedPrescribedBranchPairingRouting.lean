-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingAddresses
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingIntegral
import Mathlib.Tactic

/-! # Restrict a signed pairing atlas to the translated child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

/-- Excluding the distinguished crossing endpoint leaves exactly the two
classes of directed fast addresses and the retained addresses of the chosen
child. A line internal to that child contributes in both fast classes, at
the same edge index. -/
theorem printedBranchPairing_route_of_crossing {α : Type*} {m l : ℕ}
    (E : ((Fin m × Fin 2) ⊕ Fin l) ≃ α) (moves : α → Prop)
    (cross : Fin m) (side : Fin 2)
    (hFixed : ¬ moves (E (.inl (cross, side.rev)))) :
    let Left := {e : Fin m // e ≠ cross ∧ moves (E (.inl (e, 0)))}
    let Right := {e : Fin m // e ≠ cross ∧ moves (E (.inl (e, 1)))}
    let Slow := {i : Fin l // moves (E (.inr i))}
    ∃ F : (Left ⊕ (Right ⊕ Slow)) ≃
        {p : α // moves p ∧ p ≠ E (.inl (cross, side))},
      (∀ e : Left, (F (.inl e)).val = E (.inl (e.val, 0))) ∧
      (∀ e : Right, (F (.inr (.inl e))).val = E (.inl (e.val, 1))) ∧
      (∀ i : Slow, (F (.inr (.inr i))).val = E (.inr i.val)) := by
  classical
  intro Left Right Slow
  let I := Left ⊕ (Right ⊕ Slow)
  let a : I → (Fin m × Fin 2) ⊕ Fin l
    | .inl e => .inl (e.val, 0)
    | .inr (.inl e) => .inl (e.val, 1)
    | .inr (.inr i) => .inr i.val
  have hm (i : I) : moves (E (a i)) := by
    rcases i with e | (e | i)
    · exact e.property.2
    · exact e.property.2
    · exact i.property
  have hn (i : I) : E (a i) ≠ E (.inl (cross, side)) := by
    intro h
    have hi := E.injective h
    rcases i with e | (e | i)
    · exact e.property.1 (congrArg Prod.fst (Sum.inl.inj hi))
    · exact e.property.1 (congrArg Prod.fst (Sum.inl.inj hi))
    · exact Sum.inr_ne_inl hi
  let F (i : I) : {p : α // moves p ∧ p ≠ E (.inl (cross, side))} :=
    ⟨E (a i), hm i, hn i⟩
  have hInj : Function.Injective F := by
    intro i j he
    have h := E.injective (congrArg Subtype.val he)
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp only [a, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.coe_inj] at h ⊢ <;>
      aesop
  have hSurj : Function.Surjective F := by
    rintro ⟨p, hMove, hNe⟩
    obtain ⟨tag, rfl⟩ := E.surjective p
    rcases tag with ⟨e, γ⟩ | i
    · have he : e ≠ cross := by
        rintro rfl
        have hSide : γ ≠ side := fun h => hNe (by rw [h])
        have heq : γ = side.rev := by
          fin_cases γ <;> fin_cases side <;> simp_all
        exact hFixed (heq ▸ hMove)
      have hγ : γ = 0 ∨ γ = 1 := by fin_cases γ <;> simp
      rcases hγ with rfl | rfl
      · exact ⟨.inl ⟨e, he, hMove⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨e, he, hMove⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨i, hMove⟩), rfl⟩
  exact ⟨Equiv.ofBijective F ⟨hInj, hSurj⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end TiltedIsing.Impl.Reference.GMT17Printed
