-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget

/-! # Price the selected ordinary birth by its primitive shell activity -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel Item5InputComponent

/-- The dimensionless empty selected label array on the chronological
cutoff costs the primitive shell activity. A tag that rejects the
empty list removes the fresh local term; the ratio term is then
proportional to the selected old predecessor's tagged mass. -/
theorem emptyBirthSelectedLabelMass_sum_le_of_admissible {D : KernelChart}
    (P Q : Item5PrescribedExpansion D) (j J : ℕ) (hj : j + 1 ≤ J)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hM : 0 ≤ M) (hδ : δ ≤ 1) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (keep : List (Option ℕ) → Prop) (kind : Item5InputComponent) :
    let t := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive t
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let s := infraredScale D.shell t
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    let A := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s
    R ≤ M * s → A < ⊤ →
    (∑' n, ∑ l, emptyBirthSelectedLabelMass X H K F κ τ b R keep kind n l) ≤
      (if keep [] then ENNReal.ofReal (C * a t) else 0) +
      if kind = .regular then ENNReal.ofReal (18 * a t) * A else 0 := by
  intro t X Y H K s C A hrad hA
  have hOld : X.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : Y.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  obtain ⟨_, hzP, _, _, _⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨hLocQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  have hζ : ‖1 + KernelChart.z H‖ ≤ 2 := by
    change ‖1 + (X.history t).2‖ ≤ _
    rw [hOld]
    exact (ratio_norm_bounds (hzP.trans hsmall)).2.trans (by norm_num)
  have hξ : (1 / 2 : ℝ) ≤ ‖1 + KernelChart.z K‖ := by
    change _ ≤ ‖1 + (Y.history t).2‖
    rw [hNew]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 95 / 96).trans (ratio_norm_bounds (hzQ.trans hsmall)).1
  have hK : ‖(K (Fin.last t)).1‖ ≤ 1 := by
    change ‖(Y.history t).1‖ ≤ 1
    rw [hNew]
    exact hLocQ.trans hδ
  have hLoc : birthLocalSize H K ≤ a t := by
    change ‖(Y.history t).1 - (X.history t).1‖ + ‖(Y.history t).2 - (X.history t).2‖ ≤ _
    rw [hOld, hNew, norm_sub_rev (Q.history t).1, norm_sub_rev (Q.history t).2]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hPQ.2.2.2 t hj).2.1
  have hRatio : ‖KernelChart.z K - KernelChart.z H‖ ≤ a t :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hLoc
  refine (emptyBirthSelectedLabelMass_sum_le X H K F κ τ b R M hb hR hM hζ hξ hK keep kind
    hrad hA).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLoc (by positivity))
    · exact le_rfl
  · split_ifs
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))) A
    · exact le_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
