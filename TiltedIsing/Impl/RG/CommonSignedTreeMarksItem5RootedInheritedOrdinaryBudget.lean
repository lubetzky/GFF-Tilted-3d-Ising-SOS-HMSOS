-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedSeriesBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

/-! # Ordinary activities in the allocated inherited branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Bound the empty allocation from its earlier joined mass and the
primitive history at this shell. The local part vanishes on the marked
child. An untouched local sibling keeps the original tag test. -/
theorem inheritedEmptyChildBudget_le_of_history {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b M : ℝ)
    (hb : 1 ≤ b) (hM : 0 ≤ M) (hh : X.history (j + 1) = Y.history (j + 1))
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (a : ℝ)
    (hζ : ‖1 + (X.history (j + 1)).2‖ ≤ 2)
    (hsmall : max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ 1)
    (hact : i ≠ k ∧ keep [some (j + 1)] →
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ a)
    (cap : ENNReal)
    (hcap : Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i)
      κ b (infraredScale D.shell (j + 1)) (infraredScale D.shell (j + 1)) ≤ cap) :
    inheritedEmptyChildBudget X Y j F κ τ b (M * infraredScale D.shell (j + 1)) keep k i ≤
      cap + if i ≠ k ∧ keep [some (j + 1)] then ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * a)
      else 0 := by
  let s := infraredScale D.shell (j + 1)
  let P := if i < k then Y else X
  let H : Hist (j + 1) := fun t => P.history t.val
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  have hP : P.history (j + 1) = X.history (j + 1) := by
    unfold P
    split
    · exact hh.symm
    · rfl
  have hz : ‖1 + z‖ ≤ 2 := by
    change ‖1 + (P.history (j + 1)).2‖ ≤ 2
    rw [hP]
    exact hζ
  have hm : max ‖c‖ ‖z‖ = max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ := by
    change max ‖(P.history (j + 1)).1‖ ‖(P.history (j + 1)).2‖ = _
    rw [hP]
  unfold inheritedEmptyChildBudget
  refine add_le_add hcap ?_
  split
  · rename_i ht
    have hc : ‖c‖ ≤ min a 1 := le_min
      ((le_max_left _ _).trans (hm.trans_le (hact ht)))
      ((le_max_left _ _).trans (hm.trans_le hsmall))
    have hz' : ‖z‖ ≤ min a 1 := le_min
      ((le_max_right _ _).trans (hm.trans_le (hact ht)))
      ((le_max_right _ _).trans (hm.trans_le hsmall))
    cases hD : D.loc with
    | taylor =>
      rw [ite_eq_right (by simp [hD]), KernelChart.item5OrdinaryBranchLocalConstant, hD]
      exact (D.item5TaylorOldLocal_joined_le hD H κ b hz).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hc.trans (min_le_left ..)) (by positivity)))
    | sine =>
      simp only [KernelChart.item5OrdinaryBranchLocalConstant, hD, ite_true]
      have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
      have hR : M * s ≤ max 1 M * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs
      refine (Item5InputComponent.oldUnitLabelSlice_activity_le_of_radius D H κ b (M * s) (max 1 M)
        (zero_lt_one.trans_le hb) (mul_nonneg hM hs) (le_max_left ..) hR).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left ..))
      exact (sineLocalCost_le D b hb c z (min a 1) (min_le_right ..)
        (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le c).trans hc))
        (fun w e => (norm_le_pi_norm _ e).trans ((norm_le_pi_norm _ w).trans
          ((norm_fst_le c.2).trans ((norm_snd_le c).trans hc))))
        ((norm_snd_le c.2).trans ((norm_snd_le c).trans hc)) hz').trans
        (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity))
  · exact zero_le

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
