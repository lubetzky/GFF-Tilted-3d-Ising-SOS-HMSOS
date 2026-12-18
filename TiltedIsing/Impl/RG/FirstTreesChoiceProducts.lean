-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.FirstTreesChoiceEnvelope
import Mathlib.Tactic

/-! # Regroup independent slot choices by their actual input words

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The occurrence-to-input bijection
regroups the entire independent choice sum with no combinatorial factor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Exact sum over all independent original occurrence choices. -/
theorem firstTreeSlotChoiceSum {N : ℕ} (external fast : Fin N → ℝ) :
    (∑ S : Finset (Fin N),
      (∏ i ∈ S, external i) * ∏ i ∈ Sᶜ, fast i) =
      ∏ i, (external i+fast i) :=
  (Fintype.prod_add external fast).symm

/-- The full slot product factors over the original input/position
carrier. No restriction on coincidence of physical labels is used. -/
theorem firstTreeSlotProduct_by_inputs
    {V X : Type*} [Fintype V] [LinearOrder V]
    (words : V → List X)
    (f : Fin (Fintype.card (FirstTreeInputSlot words)) → ℝ) :
    (∏ j, f j) =
      ∏ i : V, ∏ k : Fin (words i).length,
        f ((firstTreeInputSlotEnum words).symm ⟨i,k⟩) := by
  calc
    _ = ∏ z : FirstTreeInputSlot words, f ((firstTreeInputSlotEnum words).symm z) :=
      Fintype.prod_equiv (firstTreeInputSlotEnum words) _ _ (fun j => by simp)
    _ = _ := Fintype.prod_sigma (fun z : FirstTreeInputSlot words =>
      f ((firstTreeInputSlotEnum words).symm z))

/-- Summing all occurrence choices yields exactly one local product per
actual complete input, before any support or tree overcount. -/
theorem firstTreeSlotChoiceSum_by_inputs
    {V X : Type*} [Fintype V] [LinearOrder V]
    (words : V → List X)
    (external fast : Fin (Fintype.card (FirstTreeInputSlot words)) → ℝ) :
    (∑ S : Finset (Fin (Fintype.card (FirstTreeInputSlot words))),
      (∏ j ∈ S, external j) * ∏ j ∈ Sᶜ, fast j) =
      ∏ i : V, ∏ k : Fin (words i).length,
        (external ((firstTreeInputSlotEnum words).symm ⟨i,k⟩) +
          fast ((firstTreeInputSlotEnum words).symm ⟨i,k⟩)) := by
  rw [firstTreeSlotChoiceSum,firstTreeSlotProduct_by_inputs words]

/-- Any subset of retained choices is bounded by the full independent
sum when external costs and padded integrated costs are nonnegative. -/
theorem firstTreeRestrictedChoiceSum_le {N : ℕ}
    (external fast : Fin N → ℝ) (he : ∀ i, 0 ≤ external i) (hf : ∀ i, 0 ≤ fast i)
    (choices : Finset (Finset (Fin N))) :
    (∑ S ∈ choices, (∏ i ∈ S, external i) * ∏ i ∈ Sᶜ, fast i) ≤
      ∏ i, (external i+fast i) := by
  rw [← firstTreeSlotChoiceSum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro S hS hn
  exact mul_nonneg (Finset.prod_nonneg (fun i hi => he i))
    (Finset.prod_nonneg (fun i hi => hf i))

end TiltedIsing.Impl.RG
