-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchAllocationBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities

/-! # Sum the actual untouched child components -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (inheritedChildLabelCap inheritedChildLabelCap_sum_components
  inheritedAllocatedChildBudget inheritedSingletonConstant inheritedAllocatedChildBudget_le_of_positive)

/-- The empty allocation uses the ordinary diagonal sibling budget.
At positive order the component sum consists of the regular piece. -/
theorem untouchedChildLabelCap_sum_components {D : KernelChart} {r : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (l : ℕ) (pred : ENNReal) :
    let s := infraredScale D.shell (j + 1)
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X (j + 1) F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑ c ∈ Item5InputComponent.all, untouchedChildLabelCap X j F κ τ b R C keep k i c l pred) =
      if l = 0 then Item5BranchPlacementLabel.inheritedEmptyChildBudget X X j F κ τ b R keep k i
      else untouchedChildLabelCap X j F κ τ b R C keep k i .regular l pred := by
  intro s hreg hTaylor
  by_cases hl : l = 0
  · simpa only [untouchedChildLabelCap, inheritedChildLabelCap, inheritedAllocatedChildBudget, hl, ite_true] using
      inheritedChildLabelCap_sum_components X X j F κ τ b R C hb keep k i l pred hreg hTaylor
  · unfold untouchedChildLabelCap
    simp only [hl, ite_false]
    rw [Finset.sum_ite_eq', ite_eq_left (by simp [Item5InputComponent.all]), ite_true]

/-- The only local positive child is an untagged singleton. Its old-unit
conversion is paid within the same activity cap. -/
theorem untouchedChildLabelCap_positive_le {D : KernelChart} {r l : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R Cs G : ℝ)
    (tags : Set (Option ℕ)) (k i : Fin (r + 2)) (tag : Bool) (pred : ENNReal)
    (hl : 0 < l) (hCs : 0 ≤ Cs) (hζ : ‖1 + (X.history (j + 1)).2‖ ≤ 2) :
    untouchedChildLabelCap X j F κ τ b R (Cs * G)
      (fun ts => tag = true → ∃ v ∈ ts, v ∈ tags) k i .regular l pred ≤
      pred + if tag = false ∧ l = 1 then
        ENNReal.ofReal (inheritedSingletonConstant b Cs) * ENNReal.ofReal G else 0 := by
  let p : Fin (r + 2) := if i = 0 then 1 else 0
  have hp : i ≠ p := by
    by_cases hi : i = 0
    · simp [p, hi]
    · simp [p, hi]
  let keep (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
  have he :
      untouchedChildLabelCap X j F κ τ b R (Cs * G) keep k i .regular l pred =
        inheritedAllocatedChildBudget X X j F κ τ b R (Cs * G) keep p i l pred := by
    unfold untouchedChildLabelCap inheritedAllocatedChildBudget
    rw [ite_eq_right hl.ne', ite_eq_right hl.ne', ite_eq_left rfl]
    apply congrArg (pred + ·)
    by_cases ht : l = 1 ∧ keep []
    · rw [ite_eq_left ht, ite_eq_left (show i ≠ p ∧ l = 1 ∧ keep [] from ⟨hp, ht⟩)]
    · rw [ite_eq_right ht, ite_eq_right (show ¬ (i ≠ p ∧ l = 1 ∧ keep []) from fun h => ht h.2)]
  exact he.trans_le
    (by simpa only [show (i ≠ p) = True from eq_true hp, true_and] using
      inheritedAllocatedChildBudget_le_of_positive X X j F κ τ b R Cs G tags p i tag pred hl hCs hζ)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
