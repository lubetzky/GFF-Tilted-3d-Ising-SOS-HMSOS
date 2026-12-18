-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibreSites

import Mathlib.Tactic

/-! # Counting the signed branches of a complete Wick row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- The two arrays of contracted bits describe exactly one bit per slope
child once inactive slots are fixed to `true`. This bijection uses the
word partition and holds for repeated sites and repeated leg labels. -/
noncomputable def wickSineChoiceEquiv
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i)) :
    ((i : Fin (r + 1)) → wickSineChoice (L i)) ≃
      {p : (Fin q → Bool) × (Fin q → Bool) //
        ∀ j, wickSineAxis L j = none →
          Fin.append (Fin.append p.1 p.2) (fun _ : Fin n => true) j = true} := by
  let decode {i : Fin (r + 1)} (B : Fin (q + q + n) → Bool) :
      (a : Option (WickSineLeaf d i)) → wickSineChoice a
    | none => ()
    | some leaf => B ((d.words i).get leaf.moving)
  let encode (b : (i : Fin (r + 1)) → wickSineChoice (L i)) :=
    (fun i : Fin q => wickSineOccurrenceChoice L b (Fin.castAdd n (Fin.castAdd q i)),
      fun i : Fin q => wickSineOccurrenceChoice L b (Fin.castAdd n (Fin.natAdd q i)))
  have hguard (b) : ∀ j, wickSineAxis L j = none →
      Fin.append (Fin.append (encode b).1 (encode b).2) (fun _ : Fin n => true) j = true := by
    intro j hj
    rw [show Fin.append (Fin.append (encode b).1 (encode b).2) (fun _ : Fin n => true) =
      wickSineOccurrenceChoice L b from wickSine_append_choice L b]
    exact wickSineOccurrenceChoice_eq_true_of_none L b j hj
  refine
    { toFun := fun b => ⟨encode b, hguard b⟩
      invFun := fun p i => decode (Fin.append (Fin.append p.val.1 p.val.2)
        (fun _ : Fin n => true)) (L i)
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    funext i
    change decode (Fin.append (Fin.append (encode b).1 (encode b).2)
      (fun _ : Fin n => true)) (L i) = b i
    rw [show Fin.append (Fin.append (encode b).1 (encode b).2) (fun _ : Fin n => true) =
      wickSineOccurrenceChoice L b from wickSine_append_choice L b]
    have work (a : Option (WickSineLeaf d i)) (c : wickSineChoice a)
        (hw : ∀ k, wickSineOccurrenceChoice L b ((d.words i).get k) = wickSineSlotChoice a k c) :
        decode (wickSineOccurrenceChoice L b) a = c := by
      cases a
      · rfl
      · exact (hw _).trans (by simp [wickSineSlotChoice] <;> rfl)
    exact work (L i) (b i) (wickSineOccurrenceChoice_get L b i)
  · intro p
    let B := Fin.append (Fin.append p.val.1 p.val.2) (fun _ : Fin n => true)
    let b i := decode B (L i)
    have he (j : Fin (q + q + n)) : wickSineOccurrenceChoice L b j = B j := by
      obtain ⟨⟨i,k⟩, hk⟩ := d.wordSlotsEquiv.surjective j
      change (d.words i).get k = j at hk
      rw [← hk, wickSineOccurrenceChoice_get]
      have hguard := p.property ((d.words i).get k)
      rw [wickSineAxis_get] at hguard
      dsimp only [b]
      generalize L i = a at hguard ⊢
      cases a with
      | none => exact (hguard rfl).symm
      | some leaf =>
        by_cases hmove : k = leaf.moving
        · subst k
          simp only [wickSineSlotChoice, ite_true, decode]
        · have hn := hguard (by simp [hmove])
          change (if k = leaf.moving then B ((d.words i).get leaf.moving) else true) = B _
          rw [ite_eq_right hmove]
          exact hn.symm
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · simpa only [encode, B, Fin.append_left] using he (Fin.castAdd n (Fin.castAdd q i))
    · simpa only [encode, B, Fin.append_left, Fin.append_right] using
        he (Fin.castAdd n (Fin.natAdd q i))

/-- The guard in the signed two-array sum assigns zero to each redundant
choice at an inactive slot. Equivalently, sum without a guard over
exactly one bit for each actual slope input. -/
theorem wickSineChoice_sum
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (F : (Fin q → Bool) → (Fin q → Bool) → ℂ) :
    let B b := wickSineOccurrenceChoice L b
    let u b i := B b (Fin.castAdd n (Fin.castAdd q i))
    let v b i := B b (Fin.castAdd n (Fin.natAdd q i))
    (∑ b : (i : Fin (r + 1)) → wickSineChoice (L i), F (u b) (v b)) =
      ∑ u' : Fin q → Bool, ∑ v' : Fin q → Bool,
        let b := Fin.append (Fin.append u' v') (fun _ : Fin n => true)
        (∏ j, if wickSineAxis L j = none ∧ b j = false then (0 : ℂ) else 1) * F u' v' := by
  intro B u v
  let V := (Fin q → Bool) × (Fin q → Bool)
  let guard (p : V) := ∀ j, wickSineAxis L j = none →
    Fin.append (Fin.append p.1 p.2) (fun _ : Fin n => true) j = true
  classical
  have he (p : V) :
      (∏ j, if wickSineAxis L j = none ∧
          Fin.append (Fin.append p.1 p.2) (fun _ : Fin n => true) j = false then (0 : ℂ) else 1) =
        if guard p then 1 else 0 := by
    by_cases hp : guard p
    · rw [ite_eq_left hp]
      apply Finset.prod_eq_one
      intro j _
      apply ite_eq_right
      intro h
      exact Bool.false_ne_true (h.2.symm.trans (hp j h.1))
    · rw [ite_eq_right hp]
      obtain ⟨j, hj, hb⟩ : ∃ j, wickSineAxis L j = none ∧
          Fin.append (Fin.append p.1 p.2) (fun _ : Fin n => true) j = false := by
        simpa only [guard, not_forall, not_imp, Bool.not_eq_true, exists_prop] using hp
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact ite_eq_left ⟨hj, hb⟩
  have hs := (wickSineChoiceEquiv L).sum_comp (fun p => F p.val.1 p.val.2)
  change (∑ b, F (u b) (v b)) = ∑ p : Subtype guard, F p.val.1 p.val.2 at hs
  rw [hs, ← Fintype.sum_prod_type (f := fun p : V =>
    (∏ j, if wickSineAxis L j = none ∧
      Fin.append (Fin.append p.1 p.2) (fun _ : Fin n => true) j = false then (0 : ℂ) else 1) *
      F p.1 p.2)]
  simp_rw [he, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := guard) (Finset.univ.filter guard) (by simp)
    (fun p : V => F p.1 p.2)).symm

end Row

end TiltedIsing.Impl.RG.Packet3
