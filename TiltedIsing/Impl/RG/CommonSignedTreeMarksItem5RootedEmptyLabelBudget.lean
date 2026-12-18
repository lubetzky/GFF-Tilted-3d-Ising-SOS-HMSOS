-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchActivitySum

/-! # Total budgets of the empty child label arrays -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The same field factorial and engineering factor enter the ordinary
complete-label count and the empty allocation of the sourced count. -/
theorem emptyChildLabelMass_tsum_eq_activity {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) {r : ℕ} (k i : Fin r) (c : Item5InputComponent) :
    let s := infraredScale D.shell (j + 1)
    (∑' n, ∑ l, emptyChildLabelMass X Y j F κ τ b R keep k i c n l) =
      wickSineLabelActivity b s (fun n l =>
        if D.loc = .sine then X.inheritedSineLabelSlice Y j F κ τ R keep k i c n l
        else X.inheritedTaylorLabelSlice Y (j + 1) F κ τ keep k i n l) := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  unfold wickSineLabelActivity
  apply tsum_congr
  intro n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold emptyChildLabelMass sineBranchDegreeWeight
  let f := b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)
  have hf : 0 ≤ f := by unfold f; positivity
  have hn : 0 < ((n + 2).factorial : ℝ) := by positivity
  have hdiv : ENNReal.ofReal (f / (n + 2).factorial) =
      ENNReal.ofReal f * ((n + 2).factorial : ENNReal)⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hf, ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [ENNReal.ofReal_mul (div_nonneg hf hn.le), hdiv]

/-- At an empty allocation, summing the selected component arrays gives
the recursive mass plus precisely the ordinary local activity allowed
by the same tag. In particular the marked child has no local term. -/
theorem emptyChildLabelMass_sum_components {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) {r : ℕ} (k i : Fin r) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun t => (if i < k then Y else X).history t.val
    let G := X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i
    let T (v : Item5OrdinaryRow) := X.inheritedTaylorChild Y (j + 1) F τ keep k i
      (v.1 + 1) v.2.1 v.2.2.val
    Item5OrdinaryRow.mass G κ b s s < ⊤ →
    (D.loc = .taylor → Item5OrdinaryRow.mass T κ b s s < ⊤) →
    (∑ c ∈ Item5CenteredState.selection D (j + 1) [],
      ∑' n, ∑ l, emptyChildLabelMass X Y j F κ τ b R keep k i c n l) =
      Item5OrdinaryRow.mass G κ b s s +
        if i ≠ k ∧ keep [some (j + 1)] then
          if D.loc = .sine then
            ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
              (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ R c l)
          else wickJoinedNormAt (D.item5TaylorOldLocal H) κ b s
        else 0 := by
  intro s H G T hG hT
  cases hD : D.loc with
  | sine =>
    simp only [emptyChildLabelMass_tsum_eq_activity X Y j F κ τ b R hb, hD, ite_true,
      Item5CenteredState.selection, and_self]
    exact X.inheritedSineLabelSlice_sum_activity Y j F κ τ b R hb keep k i hG
  | taylor =>
    simp only [emptyChildLabelMass_tsum_eq_activity X Y j F κ τ b R hb, hD, reduceCtorEq, ite_false,
      Item5CenteredState.selection, false_and, Finset.sum_singleton]
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    exact (Item5OrdinaryRow.regularActivitySlice_mass T hb hs (hT hD)).trans
      (X.inheritedTaylorChild_mass Y (j + 1) F κ b τ keep k i)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
