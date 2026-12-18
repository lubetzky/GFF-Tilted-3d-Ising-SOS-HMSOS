-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarryFactors
import Mathlib.Tactic

/-! # One distinguished defect in a carried complete-word product -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped Classical

private theorem norm_prod_sub_prod_le {I : Type*}
    (s : Finset I) (u v : I → ℂ) :
    ‖(∏ i ∈ s, u i) - ∏ i ∈ s, v i‖ ≤
      ∑ i ∈ s, ‖u i - v i‖ * ∏ j ∈ s.erase i, max ‖u j‖ ‖v j‖ := by
  classical
  let m (i : I) := max ‖u i‖ ‖v i‖
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let U := ∏ j ∈ s, u j
    let V := ∏ j ∈ s, v j
    let M := ∏ j ∈ s, m j
    have hU : ‖U‖ ≤ M := by
      rw [show U = ∏ j ∈ s, u j from rfl, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_left _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change ‖u i * U - v i * V‖ ≤ _
    have he : u i * U - v i * V = (u i - v i) * U + v i * (U - V) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
      (mul_le_mul (le_max_right _ _) ih (norm_nonneg _)
        (show 0 ≤ m i from (norm_nonneg (u i)).trans (le_max_left _ _)))).trans_eq ?_
    change ‖u i - v i‖ * M + m i * (∑ j ∈ s, ‖u j - v j‖ * ∏ k ∈ s.erase j, m k) = _
    rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert
      (fun h => hi (Finset.mem_erase.mp h).2)]
    exact mul_left_comm _ _ _

/-- The carried marked difference has one distinguished marked child.
The carried ordinary difference has one distinguished ordinary child
and keeps the same planar marked product, with at least one marked
child. The other children can use common endpoint envelopes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_twoEndpointProducts_sub_norm_le
    {I W : Type*} [Fintype I] (p : I → Bool × W) (U V K P : W → ℂ) :
    let ordinary := Finset.univ.filter (fun i : I => (p i).1 = false)
    let marked := Finset.univ.filter (fun i : I => (p i).1 = true)
    let prod (u k : W → ℂ) := ∏ i, if (p i).1 then k (p i).2 else u (p i).2
    let defect (s : Finset I) (f g : W → ℂ) :=
      ∑ i ∈ s, ‖f (p i).2 - g (p i).2‖ * ∏ j ∈ s.erase i, max ‖f (p j).2‖ ‖g (p j).2‖
    ‖(prod U K - prod U 0) - (prod V P - prod V 0)‖ ≤
      if marked.Nonempty then
        (∏ i ∈ ordinary, ‖U (p i).2‖) * defect marked K P +
          defect ordinary U V * (∏ i ∈ marked, ‖P (p i).2‖)
      else 0 := by
  classical
  intro ordinary marked prod defect
  have hmark : (∃ i, (p i).1 = true) ↔ marked.Nonempty := by simp [marked, Finset.Nonempty]
  have hEq := hmsosSampledShell_twoEndpointProducts_sub p U V K P
  dsimp only at hEq
  rw [hEq]
  by_cases hm : marked.Nonempty
  · rw [ite_eq_left (hmark.mpr hm), ite_eq_left hm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (norm_prod_sub_prod_le marked (fun i => K (p i).2)
        (fun i => P (p i).2)) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (norm_prod_sub_prod_le ordinary (fun i => U (p i).2)
        (fun i => V (p i).2)) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  · rw [ite_eq_right (fun h => hm (hmark.mp h)), ite_eq_right hm, norm_zero]

end TiltedIsing.Impl.Transfer

end
