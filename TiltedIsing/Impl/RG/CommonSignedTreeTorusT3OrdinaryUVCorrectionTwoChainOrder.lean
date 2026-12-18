-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedOrder
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # The ordered labels of the two-compensator chain on a white leg -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The two quadratic children retain their labels as first and second
insertions, even if their assigned sites agree. The first two indices
place the quartic and order the two compensators. -/
abbrev WhiteTwoCompensatorOrder :=
  Fin 3 × Bool × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)

/-- The reference concatenation in contracted and receiving labels. -/
@[expose] def whiteTwoCompensatorBase : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 4 * Equiv.swap 1 2 * Equiv.swap 2 6 * Equiv.swap 3 7 * Equiv.swap 5 7

/-- Cycle the three blocks and exchange the two compensator blocks. -/
@[expose] def whiteTwoCompensatorChildPerm (j : Fin 3) (flip : Bool) : Equiv.Perm (Fin 8) :=
  (if flip then Equiv.swap 4 6 * Equiv.swap 5 7 else 1) * (finRotate 8) ^ (![0,4,6] j)

/-- Permute labelled slots independently in the three reference blocks. -/
@[expose] def whiteTwoCompensatorSlotPerm (σ : Equiv.Perm (Fin 4))
    (τ υ : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 8) :=
  finSumFinEquiv.permCongr (σ.sumCongr (finSumFinEquiv.permCongr (τ.sumCongr υ)))

/-- The concatenated original labels in the production order of the
quartic and the two compensators. The original receiving labels stay
four through seven. -/
@[expose] def whiteTwoCompensatorOrder (k : WhiteTwoCompensatorOrder) : Equiv.Perm (Fin 8) :=
  whiteTwoCompensatorBase * whiteTwoCompensatorSlotPerm k.2.2.1 k.2.2.2.1 k.2.2.2.2 *
    whiteTwoCompensatorChildPerm k.1 k.2.1

/-- Every allowed child order has even block sign. The only signs left
after the reference Wick normalization come from the three independent
within-child permutations. -/
theorem physicalT3_whiteTwoCompensatorOrder_sign (k : WhiteTwoCompensatorOrder) :
    ((whiteTwoCompensatorOrder k).sign : ℂ) * pairNormalization 2 =
      (k.2.2.1.sign : ℂ) * (k.2.2.2.1.sign : ℂ) * (k.2.2.2.2.sign : ℂ) := by
  rcases k with ⟨j, flip, σ, τ, υ⟩
  have hc : (whiteTwoCompensatorChildPerm j flip).sign = 1 := by
    fin_cases j <;> cases flip <;>
      norm_num [whiteTwoCompensatorChildPerm, Equiv.Perm.sign_swap]
  have hb : whiteTwoCompensatorBase.sign = -1 := by
    norm_num [whiteTwoCompensatorBase, Equiv.Perm.sign_swap]
  simp [whiteTwoCompensatorOrder, whiteTwoCompensatorSlotPerm, hc, hb,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, pairNormalization,
    Units.val_mul, Int.cast_mul]
  ring

/-- There are three placements of the quartic, two orders of the
compensators and independent original slot orders in each child. -/
theorem physicalT3_whiteTwoCompensatorOrder_card :
    Fintype.card WhiteTwoCompensatorOrder = Nat.factorial 3 * Nat.factorial 4 * Nat.factorial 2 ^ 2 := by
  simp [WhiteTwoCompensatorOrder, Fintype.card_perm, Nat.factorial]

private def whiteTwoCompensatorBlock (i : Fin 8) : Fin 3 :=
  Fin.addCases (m := 4) (n := 4) (fun _ => 0)
    (Fin.addCases (m := 2) (n := 2) (fun _ => 1) (fun _ => 2)) i

private theorem whiteTwoCompensatorSlotPerm_block (σ : Equiv.Perm (Fin 4))
    (τ υ : Equiv.Perm (Fin 2)) (i : Fin 8) :
    whiteTwoCompensatorBlock (whiteTwoCompensatorSlotPerm σ τ υ i) =
      whiteTwoCompensatorBlock i := by
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i
  · intro j
    change whiteTwoCompensatorBlock
      (whiteTwoCompensatorSlotPerm σ τ υ ((@finSumFinEquiv 4 4) (Sum.inl j))) = _
    simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inl]
    change whiteTwoCompensatorBlock (Fin.castAdd 4 (σ j)) =
      whiteTwoCompensatorBlock (Fin.castAdd 4 j)
    have h (a : Fin 4) : whiteTwoCompensatorBlock (Fin.castAdd 4 a) = 0 :=
      Fin.addCases_left a
    exact (h (σ j)).trans (h j).symm
  · intro j
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
    · intro k
      change whiteTwoCompensatorBlock
        (whiteTwoCompensatorSlotPerm σ τ υ
          ((@finSumFinEquiv 4 4) (Sum.inr ((@finSumFinEquiv 2 2) (Sum.inl k))))) = _
      simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      change whiteTwoCompensatorBlock (Fin.natAdd 4 (Fin.castAdd 2 (τ k))) =
        whiteTwoCompensatorBlock (Fin.natAdd 4 (Fin.castAdd 2 k))
      have h (a : Fin 2) : whiteTwoCompensatorBlock
          (Fin.natAdd 4 (Fin.castAdd 2 a)) = 1 :=
        (Fin.addCases_right (Fin.castAdd 2 a)).trans (Fin.addCases_left a)
      exact (h (τ k)).trans (h k).symm
    · intro k
      change whiteTwoCompensatorBlock
        (whiteTwoCompensatorSlotPerm σ τ υ
          ((@finSumFinEquiv 4 4) (Sum.inr ((@finSumFinEquiv 2 2) (Sum.inr k))))) = _
      simp only [whiteTwoCompensatorSlotPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inr]
      change whiteTwoCompensatorBlock (Fin.natAdd 4 (Fin.natAdd 2 (υ k))) =
        whiteTwoCompensatorBlock (Fin.natAdd 4 (Fin.natAdd 2 k))
      have h (a : Fin 2) : whiteTwoCompensatorBlock
          (Fin.natAdd 4 (Fin.natAdd 2 a)) = 2 :=
        (Fin.addCases_right (Fin.natAdd 2 a)).trans (Fin.addCases_right a)
      exact (h (υ k)).trans (h k).symm

private theorem whiteTwoCompensatorChildPerm_block_injective :
    ∀ (j j' : Fin 3) (f f' : Bool),
      (∀ i : Fin 8, whiteTwoCompensatorBlock (whiteTwoCompensatorChildPerm j f i) =
        whiteTwoCompensatorBlock (whiteTwoCompensatorChildPerm j' f' i)) →
      j = j' ∧ f = f' := by decide

/-- The complete ordered word determines the labelling of all three
children and their slots before any physical site evaluation. -/
theorem whiteTwoCompensatorOrder_injective : Function.Injective whiteTwoCompensatorOrder := by
  rintro ⟨j,f,σ,τ,υ⟩ ⟨j',f',σ',τ',υ'⟩ h
  have he : whiteTwoCompensatorSlotPerm σ τ υ * whiteTwoCompensatorChildPerm j f =
      whiteTwoCompensatorSlotPerm σ' τ' υ' * whiteTwoCompensatorChildPerm j' f' := by
    change whiteTwoCompensatorBase * whiteTwoCompensatorSlotPerm σ τ υ *
      whiteTwoCompensatorChildPerm j f = whiteTwoCompensatorBase *
      whiteTwoCompensatorSlotPerm σ' τ' υ' * whiteTwoCompensatorChildPerm j' f' at h
    exact mul_left_cancel (by simpa only [mul_assoc] using h)
  obtain ⟨rfl,rfl⟩ := whiteTwoCompensatorChildPerm_block_injective j j' f f' (fun i => by
    have hi := congrArg (fun p : Equiv.Perm (Fin 8) => whiteTwoCompensatorBlock (p i)) he
    simpa only [Equiv.Perm.mul_apply, whiteTwoCompensatorSlotPerm_block] using hi)
  have hs := mul_right_cancel he
  have hslots : σ.sumCongr (finSumFinEquiv.permCongr (τ.sumCongr υ)) =
      σ'.sumCongr (finSumFinEquiv.permCongr (τ'.sumCongr υ')) :=
    finSumFinEquiv.permCongr.injective hs
  have hp : σ = σ' := by
    apply Equiv.ext
    intro i
    have h := congrArg (fun e : Equiv.Perm (Fin 4 ⊕ Fin 4) => e (Sum.inl i)) hslots
    exact Sum.inl.inj h
  have hsmall : τ.sumCongr υ = τ'.sumCongr υ' := by
    apply finSumFinEquiv.permCongr.injective
    apply Equiv.ext
    intro i
    have h := congrArg (fun e : Equiv.Perm (Fin 4 ⊕ Fin 4) => e (Sum.inr i)) hslots
    exact Sum.inr.inj h
  have hq : τ = τ' := by
    apply Equiv.ext
    intro i
    have h := congrArg (fun e : Equiv.Perm (Fin 2 ⊕ Fin 2) => e (Sum.inl i)) hsmall
    exact Sum.inl.inj h
  have hr : υ = υ' := by
    apply Equiv.ext
    intro i
    have h := congrArg (fun e : Equiv.Perm (Fin 2 ⊕ Fin 2) => e (Sum.inr i)) hsmall
    exact Sum.inr.inj h
  subst σ' τ' υ'
  rfl

end TiltedIsing.Impl.RG.Packet3
