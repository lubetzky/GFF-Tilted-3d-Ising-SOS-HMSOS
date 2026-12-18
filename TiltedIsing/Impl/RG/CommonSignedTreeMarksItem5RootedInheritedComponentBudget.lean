-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget

/-! # Sum the original inherited branches over their prepared components -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The empty-child budget contains the local activity only if the
child is unchanged and that local term passes the tag restriction. -/
@[expose] noncomputable def inheritedEmptyChildBudget {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R : ℝ)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) : ENNReal :=
  let s := infraredScale D.shell (j + 1)
  let H : Hist (j + 1) := fun t => (if i < k then Y else X).history t.val
  Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s +
    if i ≠ k ∧ keep [some (j + 1)] then
      if D.loc = .sine then
        ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
          (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ R c l)
      else wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s
    else 0

/-- The whole activity assigned to one child after summing components.
The selected mark and tag are supplied independently. -/
@[expose] noncomputable def inheritedAllocatedChildBudget {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (l : ℕ) (pred : ENNReal) : ENNReal :=
  if l = 0 then inheritedEmptyChildBudget X Y j F κ τ b R keep k i
  else pred + if i ≠ k ∧ l = 1 ∧ keep [] then ‖1 + (X.history (j + 1)).2‖ₑ *
    ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))
    else 0

/-- Summing the actual component activities counts the ordinary local
pieces once and the sourced local piece only at a singleton. -/
theorem inheritedChildLabelCap_sum_components {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (l : ℕ) (pred : ENNReal) :
    let s := infraredScale D.shell (j + 1)
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑ c ∈ Item5InputComponent.all, inheritedChildLabelCap X Y j F κ τ b R C keep k i c l pred) =
      inheritedAllocatedChildBudget X Y j F κ τ b R C keep k i l pred := by
  intro s hreg hTaylor
  have hm : Item5InputComponent.regular ∈ Item5InputComponent.all := by simp [Item5InputComponent.all]
  by_cases hl : l = 0
  · let S := Item5CenteredState.selection D (j + 1) []
    let A c := ∑' n, ∑ α, emptyChildLabelMass X Y j F κ τ b R keep k i c n α
    have hS : S ⊆ Item5InputComponent.all := by
      unfold S Item5CenteredState.selection
      split
      · exact fun _ h => h
      · exact Finset.singleton_subset_iff.mpr hm
    unfold inheritedAllocatedChildBudget inheritedChildLabelCap
    rw [ite_eq_left hl]
    simp only [hl, ite_true]
    change (∑ c ∈ Item5InputComponent.all, if c ∈ S then A c else 0) = _
    rw [← Finset.sum_filter]
    have hfilter : Item5InputComponent.all.filter (· ∈ S) = S := by
      ext c
      exact Finset.mem_filter.trans (and_iff_right_of_imp fun hc => hS hc)
    rw [hfilter]
    exact emptyChildLabelMass_sum_components X Y j F κ τ b R hb keep k i (hreg hl) (hTaylor hl)
  · unfold inheritedAllocatedChildBudget inheritedChildLabelCap
    simp only [hl, ite_false]
    rw [Finset.sum_ite_eq', ite_eq_left hm]

/-- A component's finite activity is bounded by the summed activity,
with the same tagged and untagged endpoint tests. -/
theorem inheritedChildLabelCap_le_allocatedBudget {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (l : ℕ) (pred : ENNReal)
    (c : Item5InputComponent) :
    let s := infraredScale D.shell (j + 1)
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    inheritedChildLabelCap X Y j F κ τ b R C keep k i c l pred ≤
      inheritedAllocatedChildBudget X Y j F κ τ b R C keep k i l pred := by
  intro s hreg hTaylor
  rw [← inheritedChildLabelCap_sum_components X Y j F κ τ b R C hb keep k i l pred hreg hTaylor]
  have hc : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
  exact Finset.single_le_sum (f := fun c =>
    inheritedChildLabelCap X Y j F κ τ b R C keep k i c l pred) (fun _ _ => zero_le) hc

/-- The local part of an empty allocated child is finite from its
primitive history and the actual displacement radius. -/
theorem inheritedEmptyChildBudget_lt_top_of_regularMass {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R M : ℝ)
    (hb : 0 < b) (hR : 0 ≤ R) (hM : 1 ≤ M)
    (hRs : R ≤ M * infraredScale D.shell (j + 1))
    (keep : List (Option ℕ) → Prop) (k i : Fin r)
    (hζ : ‖1 + ((if i < k then Y else X).history (j + 1)).2‖ ≤ 2)
    (hreg : Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b (infraredScale D.shell (j + 1))
        (infraredScale D.shell (j + 1)) < ⊤) :
    inheritedEmptyChildBudget X Y j F κ τ b R keep k i < ⊤ := by
  unfold inheritedEmptyChildBudget
  refine ENNReal.add_lt_top.mpr ⟨hreg, ?_⟩
  split
  · split
    · exact (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D
        (fun t => (if i < k then Y else X).history t.val) κ b R M hb hR hM hRs).trans_lt ENNReal.ofReal_lt_top
    · have hD : D.loc = .taylor := by cases hd : D.loc <;> simp_all
      exact (D.item5TaylorOldLocal_joined_le hD (fun t => (if i < k then Y else X).history t.val)
        κ b hζ).trans_lt ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
