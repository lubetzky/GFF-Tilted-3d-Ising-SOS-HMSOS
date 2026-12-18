-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum

/-! # Sum the allocations with one distinguished sourced child -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The root keeps its full sourced mass. Each other child contributes
either its bulk mass or its sourced mass with its additional point cost.
Summing the possible distinguished roots costs one factor linear in arity. -/
theorem sourcedBBF_allocation_sum_le_of_distinguished
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : (V → Bool) → ℝ) (bulk marked : V → ℝ) (α : ℝ)
    (hBulk : ∀ i, 0 ≤ bulk i) (hMarked : ∀ i, 0 ≤ marked i) (hα : 0 ≤ α)
    (h : ∀ (a : V → Bool) (i : V), a i = true →
      f a ≤ marked i * ∏ j : {j : V // j ≠ i}, if a j.val then α * marked j.val else bulk j.val) :
    (∑ a ∈ Finset.univ.erase (fun _ : V => false), f a) ≤
      ∑ i, marked i * ∏ j : {j : V // j ≠ i}, (bulk j.val + α * marked j.val) := by
  let child (a : V → Bool) (i : V) := if a i then α * marked i else bulk i
  have hChild a i : 0 ≤ child a i := by
    unfold child
    split_ifs
    · exact mul_nonneg hα (hMarked i)
    · exact hBulk i
  let term (i : V) (a : V → Bool) :=
    if a i then marked i * ∏ j : {j : V // j ≠ i}, child a j.val else 0
  have hTerm i a : 0 ≤ term i a := by
    unfold term
    split_ifs
    · exact mul_nonneg (hMarked i) (Finset.prod_nonneg fun j _ => hChild a j.val)
    · exact le_rfl
  have hAll (i : V) :
      (∑ a : V → Bool, term i a) = marked i *
        ∏ j : {j : V // j ≠ i}, (bulk j.val + α * marked j.val) := by
    let D := {j : V // j ≠ i}
    let e : {a : V → Bool // a i = true} ≃ (D → Bool) :=
      { toFun := fun a j => a.val j.val
        invFun := fun b => ⟨fun j => if hj : j = i then true else b ⟨j, hj⟩, by simp⟩
        left_inv := fun a => Subtype.ext <| funext fun j => by
          by_cases hj : j = i
          · subst j
            simp [a.property]
          · simp only [dite_eq_right hj]
        right_inv := fun b => funext fun j => by
          simp only [dite_eq_right j.property]
          rfl }
    have hRestrict :
        (∑ a : V → Bool, term i a) =
          ∑ a : {a : V → Bool // a i = true}, marked i * ∏ j : D, child a.val j.val := by
      calc
        _ = ∑ a ∈ Finset.univ.filter (fun a : V → Bool => a i = true),
            marked i * ∏ j : D, child a j.val := by
          rw [Finset.sum_filter]
        _ = _ := Finset.sum_subtype _ (fun a => by simp) _
    rw [hRestrict, ← Finset.mul_sum]
    let C (j : D) (b : Bool) := if b then α * marked j.val else bulk j.val
    have hC (a : {a : V → Bool // a i = true}) :
        (∏ j : D, child a.val j.val) = ∏ j : D, C j (e a j) := rfl
    simp only [hC]
    rw [e.sum_comp (fun a => ∏ j : D, C j (a j)), ← Fintype.prod_sum C]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp [C, add_comm]
  calc
    _ ≤ ∑ a ∈ Finset.univ.erase (fun _ : V => false), ∑ i, term i a := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hm : ∃ i, a i = true := by
        by_contra! h
        exact (Finset.ne_of_mem_erase ha) (funext fun i => Bool.eq_false_of_not_eq_true (h i))
      obtain ⟨i, hi⟩ := hm
      have hbound : f a ≤ term i a := by simpa only [term, hi, ite_true] using h a i hi
      exact hbound.trans (Finset.single_le_sum (fun j _ => hTerm j a) (Finset.mem_univ i))
    _ ≤ ∑ a : V → Bool, ∑ i, term i a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun a _ _ =>
        Finset.sum_nonneg (fun i _ => hTerm i a))
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => hAll i

end TiltedIsing.Impl.RG
