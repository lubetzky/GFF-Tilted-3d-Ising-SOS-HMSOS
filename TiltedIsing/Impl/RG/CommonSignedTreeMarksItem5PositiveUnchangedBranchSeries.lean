-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedSeriesBudget

/-! # Sum the untouched branch with the root fixed by the first source -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The untouched canonical branch counts an ordered allocation once.
The root is known from the allocation, so there is no marked-child sum. -/
@[expose] noncomputable def untouchedBranchSeries {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Bool → Fin (r + 2) → ENNReal) : ENNReal :=
  ∑' r : ℕ, ∑' owner,
    (ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))) *
    if tag then ∑ p, ∏ i, B r owner (i == p) i else ∏ i, B r owner false i

private theorem inheritedBranchSeries_root_eq {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Bool → Fin (r + 2) → ENNReal) :
    inheritedBranchSeries word hw lam tag (fun r owner k t i =>
      if k = owner 0 then B r owner t i else 0) = untouchedBranchSeries word hw lam tag B := by
  unfold inheritedBranchSeries untouchedBranchSeries
  apply tsum_congr
  intro r
  apply tsum_congr
  intro owner
  rw [tsum_fintype, Finset.sum_eq_single_of_mem (owner 0) (Finset.mem_univ _)]
  · simp only [ite_true, eq_self]
  · intro k _ hk
    have hz : ∀ f : Fin (r + 2) → Bool,
        (∏ i, if k = owner 0 then B r owner (f i) i else 0) = 0 := by
      intro f
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (r + 2))) (ite_eq_right hk)
    rw [hz (fun _ => false)]
    simp only [hz, Finset.sum_const_zero, ite_self, mul_zero]

/-- The untouched branch series has a source-order-independent coefficient
in its full-order term. In the tagged estimate one ordinary sibling can
supply the tag without an additional ordinary activity. -/
theorem untouchedBranchSeries_le_of_activityArrays {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1) (lam δ E ET : ℝ) (tag : Bool)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : lam * δ ≤ 1) (K G q : ENNReal) (hK : 1 ≤ K)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Bool → Fin (r + 2) → ENNReal)
    (hfull : ∀ r owner i, (item5AllocationSlots owner (owner 0)).length = m + 1 →
      B r owner false i ≤ (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal E else ENNReal.ofReal δ) ∧
      B r owner true i ≤ q * (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal ET else 1))
    (hlower : ∀ r owner p i, (item5AllocationSlots owner (owner 0)).length < m + 1 →
      B r owner (if tag then i == p else false) i ≤
        (if tag = true ∧ i = p then q else 1) * G ^ (item5AllocationSlots owner i).length *
        (if i ≠ owner 0 ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0
          then ENNReal.ofReal δ else K)) :
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    untouchedBranchSeries word hw lam tag B ≤
      (if tag then q else 1) * G ^ (m + 1) *
        ((if tag then ENNReal.ofReal (2 * lam * (δ * ET + E))
          else ENNReal.ofReal (2 * lam * δ * E)) + K ^ (m + 3) * S) := by
  intro S
  rw [← inheritedBranchSeries_root_eq]
  have h := inheritedBranchSeries_le_of_activityArrays word hw lam δ E ET tag hlam hδ hδ₁ hE hET
    hsmall K G q 1 hK (fun r owner k t i => if k = owner 0 then B r owner t i else 0)
  simp only [ite_self, one_mul] at h
  apply h
  · intro r owner k i hk
    by_cases hroot : k = owner 0
    · rw [hroot] at hk ⊢
      simpa only [eq_self, ite_true] using hfull r owner i hk
    · simp only [hroot, ite_false, zero_le, and_self]
  · intro r owner k p i hk
    by_cases hroot : k = owner 0
    · rw [hroot] at hk ⊢
      simpa only [eq_self, ite_true] using hlower r owner p i hk
    · simp only [hroot, ite_false, zero_le]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
