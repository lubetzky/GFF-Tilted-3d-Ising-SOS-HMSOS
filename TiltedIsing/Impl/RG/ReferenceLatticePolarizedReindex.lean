-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicSeparation
import Mathlib.Tactic

/-! # Reindexing polarized source and interaction choices -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

universe u

/-- A dependent choice on source and interaction vertices splits into independent
source and interaction choices. -/
theorem referenceLattice_sum_source_interaction_choices
    {m r : ℕ} (A : Fin m → Type u) (T : Type u)
    [∀ i, Fintype (A i)] [Fintype T]
    [∀ i : Fin m ⊕ₗ Fin r, Fintype (match i with | .inl j => A j | .inr _ => T)]
    (F : ((i : Fin m ⊕ₗ Fin r) →
      match i with | .inl j => A j | .inr _ => T) → ℂ) :
    (∑ x, F x) = ∑ s : (∀ i, A i), ∑ t : (Fin r → T),
      F (Sum.rec s t) := by
  let e : ((i : Fin m ⊕ₗ Fin r) →
      match i with | .inl j => A j | .inr _ => T) ≃
      (∀ i, A i) × (Fin r → T) :=
    { toFun := fun f => (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
      invFun := fun p => Sum.rec p.1 p.2
      left_inv := by
        intro f
        funext i
        change Fin m ⊕ Fin r at i
        cases i <;> rfl
      right_inv := by intro p; cases p; rfl }
  calc
    (∑ x, F x) = ∑ y : (∀ i, A i) × (Fin r → T), F (e.symm y) := by
      apply Fintype.sum_equiv e
      intro x
      simp
    _ = ∑ s : (∀ i, A i), ∑ t : (Fin r → T), F (Sum.rec s t) := by
      rw [Fintype.sum_prod_type]
      rfl

/-- A product over ordered source and interaction vertices factors into
its two vertex products. -/
theorem referenceLattice_prod_source_interaction_weights
    {m r : ℕ} (c : Fin m → ℂ) (v : Fin r → ℂ) :
    (∏ i : Fin m ⊕ₗ Fin r, (match i with | .inl j => c j | .inr j => v j)) =
      (∏ i, c i) * ∏ j, v j := by
  let w : Fin m ⊕ₗ Fin r → ℂ := fun i =>
    match i with | .inl j => c j | .inr j => v j
  let w' : Fin m ⊕ Fin r → ℂ := Sum.elim c v
  have hw (i : Fin m ⊕ₗ Fin r) : w i = w' (ofLex i) := by
    change Fin m ⊕ Fin r at i
    cases i <;> rfl
  change (∏ i, w i) = _
  rw [Fintype.prod_equiv ofLex w w' hw, Fintype.prod_sum_type w']
  rfl

end TiltedIsing.Impl.RG
