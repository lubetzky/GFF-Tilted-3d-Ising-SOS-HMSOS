-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots

import Mathlib.Tactic

/-! # Full and initial-tagged sums split by the actual contraction addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- A nonnegative sum on the canonical outgoing addresses splits into
carry, self and branching, with the same equality on the subfamily
of addresses meeting the initial remainder. -/
theorem KernelRoots.contract_sum_split {p}
    (U : KernelRoots p) (g : JetKernelOneStepPairingData p)
    (f : (U.contract g).Ix → ENNReal) :
    let O := U.contract g
    let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
    let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
    (∑' i, f i) =
      (∑' i : U.Ix, f (.inl i)) + (∑' a : A, f (.inr (.inl a))) +
        ∑' a : B, f (.inr (.inr a)) ∧
    (∑' i : {i : O.Ix // O.initialR i = true}, f i.val) =
      (∑' i : {i : U.Ix // U.initialR i = true}, f (.inl i.val)) +
      (∑' a : {a : A // O.initialR (.inr (.inl a)) = true}, f (.inr (.inl a.val))) +
      ∑' a : {a : B // O.initialR (.inr (.inr a)) = true}, f (.inr (.inr a.val)) := by
  intro O A B
  constructor
  · let F : U.Ix ⊕ A ⊕ B → ENNReal := f
    change (∑' i, F i) =
      (∑' i : U.Ix, F (.inl i)) + (∑' a : A, F (.inr (.inl a))) + ∑' a : B, F (.inr (.inr a))
    rw [ENNReal.summable.tsum_sum ENNReal.summable (f := F)]
    rw [ENNReal.summable.tsum_sum ENNReal.summable (f := fun a : A ⊕ B => F (.inr a)),
      add_assoc]
  · let I := {i : U.Ix // U.initialR i = true}
    let P := {a : A // O.initialR (.inr (.inl a)) = true}
    let Q := {a : B // O.initialR (.inr (.inr a)) = true}
    let e : I ⊕ P ⊕ Q ≃ {i : O.Ix // O.initialR i = true} :=
      { toFun := fun s => match s with
          | .inl i => ⟨.inl i.val, i.property⟩
          | .inr (.inl a) => ⟨.inr (.inl a.val), a.property⟩
          | .inr (.inr a) => ⟨.inr (.inr a.val), a.property⟩
        invFun := fun s => match s with
          | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
          | ⟨.inr (.inl a), h⟩ => .inr (.inl ⟨a, h⟩)
          | ⟨.inr (.inr a), h⟩ => .inr (.inr ⟨a, h⟩)
        left_inv := fun s => by rcases s with _ | (_ | _) <;> rfl
        right_inv := fun ⟨s, h⟩ => by rcases s with _ | (_ | _) <;> rfl }
    rw [← e.tsum_eq]
    have h₁ := ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun i : I ⊕ P ⊕ Q => f (e i).val)
    have h₂ := ENNReal.summable.tsum_sum ENNReal.summable
      (f := fun a : P ⊕ Q => f (e (.inr a)).val)
    rw [h₁, h₂, add_assoc]
    rfl

end TiltedIsing.Impl.RG.Packet3
