-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceAssembly

import Mathlib.Tactic

/-! # Uniform numerical choices for the two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Choose the unmarked cap before the marked cap at each order, with
one lower-order majorant for both. This gives the eighth-gap bounds
used by the old channels and by the fresh forcing terms. -/
theorem packet9_twoCapReserves
    {α a₀ L₀ L₁ : ℝ} (hα : α < decay (1 / 4))
    (seedSide seedMarked : ℕ → ℝ) (untouched : ℕ → ℝ → ℝ)
    (inherited fresh : ℕ → ℝ → ℝ → ℝ) :
    ∃ side cap lower : ℕ → ℝ,
      ∀ n, 1 ≤ lower n ∧ 0 ≤ side n ∧ side n ≤ cap n ∧
        seedSide n ≤ side n ∧ seedMarked n ≤ cap n ∧
        (∀ q < n, cap q ≤ lower n ∧ side q + L₀ ≤ lower n ∧ 18 * a₀ * side q + L₁ ≤ lower n) ∧
        untouched n (lower n) ≤ (decay (1 / 4) - α) / 8 * side n ∧
        inherited n (lower n) (side n) ≤ (decay (1 / 4) - α) / 8 * cap n ∧
        fresh n (lower n) (side n) ≤ (decay (1 / 4) - α) / 8 * cap n := by
  let gap := decay (1 / 4) - α
  have hg : 0 < gap := sub_pos.mpr hα
  let allowance (u t : ℝ) := max 0 (max t (max (u + L₀) (18 * a₀ * u + L₁)))
  let low (n : ℕ) (prev : Fin n → ℝ × ℝ) := 1 + ∑ i, allowance (prev i).1 (prev i).2
  let unmarked n K := max (max 0 (seedSide n)) (8 * max 0 (untouched n K) / gap)
  let marked n K u := max u (max (seedMarked n)
    (8 * max 0 (max (inherited n K u) (fresh n K u)) / gap))
  let step (n : ℕ) (prev : (j : ℕ) → j < n → ℝ × ℝ) : ℝ × ℝ :=
    let K := low n (fun i => prev i i.isLt)
    let u := unmarked n K
    (u, marked n K u)
  let R (n : ℕ) : ℝ × ℝ := Nat.strongRecOn n step
  let K n := low n (fun i => R i)
  have hR n : R n = (unmarked n (K n), marked n (K n) (unmarked n (K n))) :=
    Nat.strongRecOn_eq step n
  have hU n : (R n).1 = unmarked n (K n) := congrArg Prod.fst (hR n)
  have hT n : (R n).2 = marked n (K n) (R n).1 := by
    rw [hU n]
    exact congrArg Prod.snd (hR n)
  refine ⟨fun n => (R n).1, fun n => (R n).2, K, ?_⟩
  intro n
  dsimp only
  have hlow : 1 ≤ K n := by
    unfold K low
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hPrevious q (hq : q < n) :
      allowance (R q).1 (R q).2 ≤ K n := by
    let i : Fin n := ⟨q, hq⟩
    have hsingle : allowance (R i).1 (R i).2 ≤ ∑ t : Fin n, allowance (R t).1 (R t).2 :=
      Finset.single_le_sum
        (f := fun t : Fin n => allowance (R t).1 (R t).2)
        (fun t _ => show 0 ≤ allowance (R t).1 (R t).2 from le_max_left _ _)
        (Finset.mem_univ i)
    exact hsingle.trans (le_add_of_nonneg_left zero_le_one)
  have hFee (x y : ℝ) (h : 8 * x / gap ≤ y) : x ≤ gap / 8 * y := by
    have h' := (div_le_iff₀ hg).mp h
    nlinarith
  rw [show decay (1/4) - α = gap from rfl]
  refine ⟨hlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [hT]
    exact le_max_left _ _
  · rw [hU]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [hT]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · intro q hq
    have h := hPrevious q hq
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans h),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h)),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))⟩
  · apply (le_max_right 0 _).trans
    apply hFee
    rw [hU]
    exact le_max_right _ _
  · apply ((le_max_left _ _).trans (le_max_right 0 _)).trans
    apply hFee
    rw [hT]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · apply ((le_max_right _ _).trans (le_max_right 0 _)).trans
    apply hFee
    rw [hT]
    exact (le_max_right _ _).trans (le_max_right _ _)

end TiltedIsing.Impl.RG.Weak51
end
