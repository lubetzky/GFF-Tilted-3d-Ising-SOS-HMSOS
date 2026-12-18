-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Ordered retained slots and their factorial

A retained embedding determines a set of slots and a permutation of
its increasing enumeration. Once the signs from a reordering of the
retained slots have cancelled, the outgoing factorial pays the
number of orders of that set.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- A finite ordered set of slots viewed as the chosen increasing
embedding. -/
@[expose] def planeTopSortedSelection {α : Type*} [LinearOrder α] {k : ℕ}
    (S : {S : Finset α // S.card = k}) : Fin k ↪ α :=
  (S.val.orderIsoOfFin S.property).toEquiv.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

private def planeTopSelectionFromOrder {α : Type*} [LinearOrder α] {k : ℕ}
    (p : {S : Finset α // S.card = k} × Equiv.Perm (Fin k)) : Fin k ↪ α :=
  p.2.toEmbedding.trans (planeTopSortedSelection p.1)

private theorem planeTopSelectionFromOrder_map_univ {α : Type*} [LinearOrder α] {k : ℕ}
    (p : {S : Finset α // S.card = k} × Equiv.Perm (Fin k)) :
    Finset.univ.map (planeTopSelectionFromOrder p) = p.1.val := by
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((p.1.val.orderIsoOfFin p.1.property) (p.2 i)).property
  · intro ha
    refine ⟨p.2.symm ((p.1.val.orderIsoOfFin p.1.property).symm ⟨a, ha⟩), ?_⟩
    change ((p.1.val.orderIsoOfFin p.1.property)
      (p.2 (p.2.symm ((p.1.val.orderIsoOfFin p.1.property).symm ⟨a, ha⟩)))).val = a
    rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

private theorem planeTopSelectionFromOrder_injective {α : Type*} [LinearOrder α] {k : ℕ} :
    Function.Injective (planeTopSelectionFromOrder (α := α) (k := k)) := by
  rintro ⟨S, σ⟩ ⟨T, τ⟩ h
  have hST : S = T := by
    apply Subtype.ext
    simpa only [planeTopSelectionFromOrder_map_univ] using congrArg (Finset.univ.map) h
  subst T
  refine Prod.ext rfl (Equiv.ext fun i => (planeTopSortedSelection S).injective ?_)
  exact congrArg (fun e : Fin k ↪ α => e i) h

private theorem planeTopSelectionFromOrder_surjective {α : Type*} [LinearOrder α] {k : ℕ} :
    Function.Surjective (planeTopSelectionFromOrder (α := α) (k := k)) := by
  intro e
  let S : {S : Finset α // S.card = k} := ⟨Finset.univ.map e, by simp⟩
  let U : Fin k ≃ S.val := Equiv.ofBijective
    (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h), by
      rintro ⟨a, ha⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ha
      exact ⟨i, Subtype.ext hi⟩⟩
  let O := (S.val.orderIsoOfFin S.property).toEquiv
  refine ⟨⟨S, U.trans O.symm⟩, ?_⟩
  ext i
  change (O (O.symm (U i))).val = e i
  rw [O.apply_symm_apply]
  rfl

/-- An external slot embedding is the sorted subset and a permutation
of its slots. This bijection uses the given order on the carrier. -/
noncomputable def planeTopOrderedSelectionEquiv {α : Type*} [LinearOrder α] {k : ℕ} :
    ({S : Finset α // S.card = k} × Equiv.Perm (Fin k)) ≃ (Fin k ↪ α) :=
  Equiv.ofBijective planeTopSelectionFromOrder
    ⟨planeTopSelectionFromOrder_injective, planeTopSelectionFromOrder_surjective⟩

/-- The external factorial in the alternating extraction cancels
the number of orders of a retained set for an invariant summand. -/
theorem planeTopOrderedSelection_average_of_invariant {α : Type*}
    [Fintype α] [LinearOrder α] {k : ℕ} (F : (Fin k ↪ α) → ℂ)
    (hF : ∀ e (σ : Equiv.Perm (Fin k)), F (σ.toEmbedding.trans e) = F e) :
    (k.factorial : ℂ)⁻¹ * (∑ e, F e) =
      ∑ S : {S : Finset α // S.card = k}, F (planeTopSortedSelection S) := by
  classical
  have h : (∑ p : {S : Finset α // S.card = k} × Equiv.Perm (Fin k),
      F (planeTopSelectionFromOrder p)) = ∑ e, F e := by
    apply Fintype.sum_equiv planeTopOrderedSelectionEquiv
    intro p
    rfl
  rw [← h, Fintype.sum_prod_type]
  simp only [planeTopSelectionFromOrder, hF, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native
