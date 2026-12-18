-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthCutoffSeries

/-! # Sum the component activities of an allocated branch birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent (birthLocalSize)

/-- Only the regular component contributes at positive source order.
The selected array retains its change factor, and both local terms
are gated by acceptance of the empty tag list. -/
theorem birthChildComponentCap_sum_positive
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R Cs Cd M : ℝ) (keep : List (Option ℕ) → Prop)
    (k i : Fin r) {l : ℕ} (hl : 0 < l) (pred : ENNReal) :
    let t := j + 1
    let ζ := 1 + (X.history t).2
    let ξ := 1 + (Y.history t).2
    let ξi := 1 + ((if i < k then Y else X).history t).2
    let singleton C := (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
      (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
    (∑ c ∈ Item5InputComponent.all, birthChildComponentCap X Y j F κ τ b R Cs Cd M keep k i c l pred) =
      if i = k then ENNReal.ofReal (18 * ‖ξ - ζ‖) * pred +
        ‖ζ‖ₑ * (if l = 1 ∧ keep [] then singleton Cd else 0)
      else pred + ‖ξi‖ₑ * (if l = 1 ∧ keep [] then singleton Cs else 0) := by
  intro t ζ ξ ξi singleton
  have hn : (List.replicate l ((0, 0) : CoefficientRgEdge)) ≠ [] := by
    intro h
    apply hl.ne'
    have he := congrArg List.length h
    simpa only [List.length_replicate, List.length_nil] using he
  have hm : Item5InputComponent.regular ∈ Item5InputComponent.all := by simp [Item5InputComponent.all]
  simp only [birthChildComponentCap, Item5CenteredState.selection, hn, and_false, ite_false,
    hl.ne', Finset.mem_singleton, Finset.sum_ite_eq', hm, ite_true]
  rfl

/-- An empty untouched child is precisely the ordinary component
budget of its chronological side, with the same tag and cutoff. -/
theorem birthChildComponentCap_sum_emptySibling
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R Cs Cd M : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    (k i : Fin r) (hi : i ≠ k) (pred : ENNReal) :
    let t := j + 1
    let s := infraredScale D.shell t
    let Z := if i < k then Y else X
    Item5OrdinaryRow.mass (Z.inheritedOrdinaryRegularRows Z t F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor → Item5OrdinaryRow.mass (fun v => Z.inheritedTaylorChild Z t F τ keep k i
      (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑ c ∈ Item5InputComponent.all, birthChildComponentCap X Y j F κ τ b R Cs Cd M keep k i c 0 pred) =
      inheritedEmptyChildBudget Z Z j F κ τ b R keep k i := by
  intro t s Z hord ht
  have hall := inheritedChildLabelCap_sum_components Z Z j F κ τ b R Cs hb keep k i 0 pred
    (fun _ => hord) (fun _ => ht)
  refine Eq.trans ?_ (hall.trans (by rw [inheritedAllocatedChildBudget, ite_eq_left rfl]))
  apply Finset.sum_congr rfl
  intro c _
  unfold birthChildComponentCap
  simp only [List.replicate_zero, ite_true, ite_eq_right hi]
  by_cases hc : c ∈ Item5CenteredState.selection D (j + 1) []
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, inheritedChildLabelCap]
    simp only [hc, ite_true, ite_false]

/-- An empty selected child spends the primitive local change only
when its empty tag list is accepted. Its ratio change always carries
the tag restriction of the old predecessor. -/
theorem birthChildComponentCap_sum_emptySelected
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R Cs Cd M : ℝ) (keep : List (Option ℕ) → Prop)
    (k : Fin r) (pred : ENNReal) :
    let t := j + 1
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    let S := Item5CenteredState.selection D t []
    (∑ c ∈ Item5InputComponent.all, birthChildComponentCap X Y j F κ τ b R Cs Cd M keep k k c 0 pred) =
      (S.card : ENNReal) * (if keep [] then ENNReal.ofReal (C * birthLocalSize H K) else 0) +
      ENNReal.ofReal (18 * ‖(Y.history t).2 - (X.history t).2‖) *
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s := by
  intro t s H K C S
  have hm : Item5InputComponent.regular ∈ Item5InputComponent.all := by simp [Item5InputComponent.all]
  have hS : S ⊆ Item5InputComponent.all := by
    unfold S Item5CenteredState.selection
    split
    · exact fun _ h => h
    · exact Finset.singleton_subset_iff.mpr hm
  have hreg : Item5InputComponent.regular ∈ S := by
    unfold S Item5CenteredState.selection
    split
    · exact hm
    · exact Finset.mem_singleton_self _
  unfold birthChildComponentCap
  simp only [ite_true, List.replicate_zero, add_sub_add_left_eq_sub]
  rw [← Finset.sum_filter]
  have hf : Item5InputComponent.all.filter (· ∈ S) = S := by
    ext c
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun hc => hS hc)
  change (∑ c ∈ Item5InputComponent.all.filter (· ∈ S), _) = _
  rw [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hreg, Finset.sum_const, nsmul_eq_mul]
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
