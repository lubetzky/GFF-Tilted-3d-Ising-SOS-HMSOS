-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Complementary splits of two labeled sources -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem permFinTwo_apply_one (t : Equiv.Perm (Fin 2)) : t 1 ≠ t 0 :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) (t.injective h)

private theorem permFinTwo_evalZero_bijective :
    Function.Bijective (fun t : Equiv.Perm (Fin 2) => t.symm 0) := by
  constructor
  · intro t u h
    suffices t.symm = u.symm from congrArg Equiv.symm this
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h
    · have ht := permFinTwo_apply_one t.symm
      have hu := permFinTwo_apply_one u.symm
      have ht0 := (t.symm 0).isLt
      have ht1 := (t.symm 1).isLt
      have hu1 := (u.symm 1).isLt
      apply Fin.ext
      change (t.symm 1).val = (u.symm 1).val
      have h' : (t.symm 0).val = (u.symm 0).val := congrArg Fin.val h
      have ht' : (t.symm 1).val ≠ (t.symm 0).val := fun he => ht (Fin.ext he)
      have hu' : (u.symm 1).val ≠ (u.symm 0).val := fun he => hu (Fin.ext he)
      omega
  · intro i
    refine ⟨Equiv.swap 0 i, ?_⟩
    simp

/-- Each ordered split into two singleton source sets is indexed
once by the source permutation acting on the first slot. -/
theorem referenceUV_sum_twoSourceSingletons {A : Type*} [AddCommMonoid A]
    (F : Finset (Fin 2) → A) (h₀ : F ∅ = 0) (h₂ : F Finset.univ = 0) :
    (∑ J : Finset (Fin 2), F J) = ∑ t : Equiv.Perm (Fin 2), F {t.symm 0} := by
  classical
  let e := Equiv.ofBijective _ permFinTwo_evalZero_bijective
  have h : (Finset.univ : Finset (Finset (Fin 2))) =
      insert ∅ (insert Finset.univ {({0} : Finset (Fin 2)), {1}}) := by decide
  calc
    _ = F {0} + F {1} := by
      rw [h, Finset.sum_insert (by decide), h₀, zero_add,
        Finset.sum_insert (by decide), h₂, zero_add, Finset.sum_pair (by decide)]
    _ = ∑ i : Fin 2, F {i} := by rw [Fin.sum_univ_two]
    _ = _ := (e.sum_comp (fun i => F {i})).symm

/-- The complement of the singleton assigned to the first block is
the singleton assigned to the second block. -/
theorem referenceUV_twoSourceSingleton_complement (t : Equiv.Perm (Fin 2)) :
    (Finset.univ : Finset (Fin 2)) \ {t.symm 0} = {t.symm 1} := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
  obtain ⟨k, rfl⟩ := t.symm.surjective i
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases k <;> decide

end TiltedIsing.Impl.RG
