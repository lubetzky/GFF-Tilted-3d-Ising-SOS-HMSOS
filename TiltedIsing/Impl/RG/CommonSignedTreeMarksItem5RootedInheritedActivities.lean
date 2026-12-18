-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget

import Mathlib.Tactic

/-! # Child activities in the original inherited branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

variable {D : KernelChart}

/-- The numerical cost of the untouched singleton at unit source growth.
The factor two bounds the conversion to its old field units. -/
@[expose] noncomputable def inheritedSingletonConstant (b Cs : ℝ) : ℝ :=
  2 * Fintype.card (Fin 2 → JetLeg) * (3 * (b ^ 2 / 2 * Cs))

/-- At positive allocation the component sum consists of the recursive
child and, only for an untouched untagged singleton, the local source. -/
theorem inheritedAllocatedChildBudget_le_of_positive {r l : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R Cs G : ℝ)
    (tags : Set (Option ℕ)) (k i : Fin r) (tag : Bool) (pred : ENNReal)
    (hl : 0 < l) (hCs : 0 ≤ Cs) (hζ : ‖1 + (X.history (j + 1)).2‖ ≤ 2) :
    inheritedAllocatedChildBudget X Y j F κ τ b R (Cs * G)
      (fun ts => tag = true → ∃ v ∈ ts, v ∈ tags) k i l pred ≤
      pred + if i ≠ k ∧ tag = false ∧ l = 1 then
        ENNReal.ofReal (inheritedSingletonConstant b Cs) * ENNReal.ofReal G else 0 := by
  unfold inheritedAllocatedChildBudget
  simp only [hl.ne', ite_false]
  apply add_le_add (le_refl pred)
  by_cases ht : i ≠ k ∧ tag = false ∧ l = 1
  · obtain ⟨hik, rfl, rfl⟩ := ht
    simp only [Bool.false_eq_true, false_implies, and_true, ite_eq_left hik]
    have hz : ‖1 + (X.history (j + 1)).2‖ₑ ≤ (2 : ENNReal) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hζ
    refine (mul_le_mul_left hz _).trans_eq ?_
    simp only [inheritedSingletonConstant,
      ENNReal.ofReal_mul (show 0 ≤ 2 * (Fintype.card (Fin 2 → JetLeg) : ℝ) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
      ENNReal.ofReal_mul (show 0 ≤ (3 : ℝ) by norm_num),
      ENNReal.ofReal_mul (show 0 ≤ b ^ 2 / 2 by positivity),
      ENNReal.ofReal_mul hCs, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    ac_rfl
  · rw [ite_eq_right ht, ite_eq_right]
    rintro ⟨hik, hlen, ht'⟩
    cases tag
    · exact ht ⟨hik, rfl, hlen⟩
    · simpa using ht' rfl

/-- The sum of the ordered allocation lengths is the source order. -/
theorem allocationLength_sum (m r : ℕ) (owner : Fin m → Fin r) :
    (∑ i, (item5AllocationSlots owner i).length) = m := by
  calc
    _ = ∑ i, Fintype.card {p : Fin m // owner p = i} := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (item5AllocationSlotsEquiv owner i))
    _ = m := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv owner), Fintype.card_fin]

/-- When all sources are allocated to the marked child, every sibling
has an empty allocation. -/
theorem allocationLength_eq_zero_of_full {m r : ℕ} (owner : Fin m → Fin r)
    {k i : Fin r} (hfull : (item5AllocationSlots owner k).length = m) (hi : i ≠ k) :
    (item5AllocationSlots owner i).length = 0 := by
  have hsum := allocationLength_sum m r owner
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hfull] at hsum
  have hle := Finset.single_le_sum (f := fun i => (item5AllocationSlots owner i).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  omega

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
