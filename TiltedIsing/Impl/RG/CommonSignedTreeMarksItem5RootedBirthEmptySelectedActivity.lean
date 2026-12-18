-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedSlices

/-! # Sum the complete empty selected label array -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent

private theorem weight_label_sum (b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (A : (n : ℕ) → (Fin n → JetLeg) → ℝ) :
    (∑' n, ∑ l : Fin (n + 2) → JetLeg,
      ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) * ENNReal.ofReal (A (n + 2) l)) =
      wickSineLabelActivity b s A := by
  unfold wickSineLabelActivity
  apply tsum_congr
  intro n
  rw [← Finset.mul_sum]
  congr 1
  unfold sineBranchDegreeWeight
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  norm_num

/-- The complete selected empty label array is charged to the local
history change and the tagged or untagged old predecessor. When the
tag restriction rejects the empty tag list only the ratio contribution
can survive, with the same restriction on that predecessor. -/
theorem emptyBirthSelectedLabelMass_sum_le {D : KernelChart} {j : ℕ}
    (X : Item5PrimitivePrefix D) (H K : Hist (j + 1)) (F : Item5Cutoff)
    (κ τ b R M : ℝ) (hb : 0 < b) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hζ : ‖1 + KernelChart.z H‖ ≤ 2) (hξ : (1 / 2 : ℝ) ≤ ‖1 + KernelChart.z K‖)
    (hK : ‖(K (Fin.last (j + 1))).1‖ ≤ 1)
    (keep : List (Option ℕ) → Prop) (kind : Item5InputComponent) :
    let s := infraredScale D.shell (j + 1)
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    let A := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X (j + 1) F τ keep) κ b s s
    R ≤ M * s → A < ⊤ →
      (∑' n, ∑ l, emptyBirthSelectedLabelMass X H K F κ τ b R keep kind n l) ≤
        (if keep [] then ENNReal.ofReal (C * birthLocalSize H K) else 0) +
        if kind = .regular then ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖) * A else 0 := by
  intro s C A hrad hA
  let L (n : ℕ) (l : Fin n → JetLeg) := birthLocalLabelSlice D H K κ R keep kind l
  let S := Item5OrdinaryRow.regularActivitySlice (emptyBirthPredecessorRows X (j + 1) F τ keep) κ s
  let B := ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖)
  let W n := ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hloc := birthLocalLabelSlice_activity_le D H K κ b R M hb hR hM hζ hξ hK keep kind hrad
  have hL : (∑' n, ∑ l : Fin (n + 2) → JetLeg, W n * ENNReal.ofReal (L _ l)) =
      wickSineLabelActivity b s L := weight_label_sum b s hb hs L
  have hS : (∑' n, ∑ l : Fin (n + 2) → JetLeg, W n * ENNReal.ofReal (S _ l)) = A :=
    (weight_label_sum b s hb hs S).trans (Item5OrdinaryRow.regularActivitySlice_mass _ hb hs hA)
  change (∑' n, ∑ l : Fin (n + 2) → JetLeg, W n *
    (ENNReal.ofReal (L _ l) + if kind = .regular then B * ENNReal.ofReal (S _ l) else 0)) ≤ _
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [ENNReal.tsum_add, hL]
  apply add_le_add hloc
  by_cases hk : kind = .regular
  · simp only [hk, ite_true]
    simp_rw [mul_left_comm (W _), ← Finset.mul_sum, ENNReal.tsum_mul_left]
    simpa only [← Finset.mul_sum] using (congrArg (B * ·) hS).le
  · simp [hk]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
