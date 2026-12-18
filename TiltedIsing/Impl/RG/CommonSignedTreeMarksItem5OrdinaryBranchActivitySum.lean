-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity

import Mathlib.Tactic

/-! # Separating recursive and local activities in an ordinary sine branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Summing all components at one original child counts the earlier
joined mass and the old-unit local activity once each. At the marked
child, only the earlier marked row appears. -/
theorem inheritedSineLabelSlice_sum_activity {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b)
    (keep : List (Option ℕ) → Prop) {r : ℕ} (k i : Fin r) :
    let s := infraredScale D.shell (j + 1)
    let A := X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i
    let H : Hist (j + 1) := fun u => (if i < k then Y else X).history u.val
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      (∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
        (X.inheritedSineLabelSlice Y j F κ τ R keep k i c)) =
      Item5OrdinaryRow.mass A κ b s s +
        if i ≠ k ∧ keep [some (j + 1)] then
          ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
            (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ R c l)
        else 0 := by
  intro s A H hA
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let U := Item5InputComponent.all
  let W c := wickSineLabelActivity b s (X.inheritedSineLabelSlice Y j F κ τ R keep k i c)
  let V c := wickSineLabelActivity b s (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ R c l)
  have hU : Item5InputComponent.regular ∈ U := by simp [U, Item5InputComponent.all]
  have hW : W .regular = Item5OrdinaryRow.mass A κ b s s := by
    have he : X.inheritedSineLabelSlice Y j F κ τ R keep k i .regular =
        Item5OrdinaryRow.regularActivitySlice A κ s := by
      funext n l
      rw [inheritedSineLabelSlice, ite_eq_left rfl]
    unfold W
    rw [he]
    exact Item5OrdinaryRow.regularActivitySlice_mass A hb hs hA
  have hV : V .regular = 0 := by simp [V, Item5InputComponent.oldUnitLabelSlice, wickSineLabelActivity]
  have hsum (Q : Item5InputComponent → ENNReal) :
      (∑ c ∈ U, Q c) = Q .regular + ∑ c ∈ U.erase .regular, Q c := by
    rw [← Finset.sum_erase_add _ _ hU, add_comm]
  change (∑ c ∈ U, W c) = _ + if _ then ∑ c ∈ U, V c else 0
  rw [hsum W, hW]
  congr 1
  by_cases ht : i ≠ k ∧ keep [some (j + 1)]
  · rw [ite_eq_left ht, hsum V, hV, zero_add]
    apply Finset.sum_congr rfl
    intro c hc
    unfold W V
    congr 1
    funext n l
    rw [inheritedSineLabelSlice, ite_eq_right (Finset.mem_erase.mp hc).1, ite_eq_left ht]
  · rw [ite_eq_right ht]
    apply Finset.sum_eq_zero
    intro c hc
    simp [W, inheritedSineLabelSlice, (Finset.mem_erase.mp hc).1, ht, wickSineLabelActivity]

/-- Finiteness of the actual component sum follows from the earlier
regular mass and the primitive displacement-radius bound. -/
theorem inheritedSineLabelSlice_sum_activity_lt_top {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ τ b R M : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (hM : 1 ≤ M) (hRs : R ≤ M * infraredScale D.shell (j + 1))
    (keep : List (Option ℕ) → Prop) {r : ℕ} (k i : Fin r) :
    let s := infraredScale D.shell (j + 1)
    let A := X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      (∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
        (X.inheritedSineLabelSlice Y j F κ τ R keep k i c)) < ⊤ := by
  intro s A hA
  rw [X.inheritedSineLabelSlice_sum_activity Y j F κ τ b R hb keep k i hA]
  apply ENNReal.add_lt_top.mpr
  refine ⟨hA, ?_⟩
  split
  · exact (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D
      (fun u : Fin (j + 2) => (if i < k then Y else X).history u.val)
      κ b R M hb hR hM hRs).trans_lt ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
