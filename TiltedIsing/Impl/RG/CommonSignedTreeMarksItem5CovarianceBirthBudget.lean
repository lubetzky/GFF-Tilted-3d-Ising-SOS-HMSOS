-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchUnits

import Mathlib.Tactic

/-! # Field-unit budgets at a fresh covariance birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

private theorem ratio_norm_bounds {z : ℂ} (h : ‖z‖ ≤ 1 / 96) :
    95 / 96 ≤ ‖1 + z‖ ∧ ‖1 + z‖ ≤ 97 / 96 := by
  have hupper := norm_add_le (1 : ℂ) z
  have hlower := norm_sub_norm_le (1 : ℂ) (-z)
  simp only [norm_one, norm_neg, sub_neg_eq_add] at hlower hupper
  exact ⟨by linarith only [h, hlower], by linarith only [h, hupper]⟩

/-- Both old-unit controls and the relative line and entry control can
be used at the visited birth shell. In paired units the marked line
and residual-entry estimates share the same activity bound, obtained
by adding the incoming ratio variation once. -/
theorem covarianceBirth_ratioPrice_le_of_admissible (X Y : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ} {J j : ℕ}
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κ b ρ c₁ cΓ M η aIn a J)
    (hδ : Cz * δ ^ 2 ≤ 1 / 96) (hj : j ≤ J) :
    let zx := (X.history j).2
    let zy := (Y.history j).2
    D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M ∧
    D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M ∧
    X.RelativePairing Y j κ c₁ cΓ M (a j) ∧
    1 + zx ≠ 0 ∧ 1 + zy ≠ 0 ∧
    0 ≤ a j ∧
    max ‖1 + zx‖ ‖1 + zy‖ ≤ 97 / 96 ∧
    ‖1 + zy‖ * a j + ‖zy - zx‖ ≤ (193 / 96) * a j := by
  intro zx zy
  obtain ⟨_, hx, _, _, hSx⟩ := hX.2.2.2.2.2.2 j hj
  obtain ⟨_, hy, _, _, hSy⟩ := hY.2.2.2.2.2.2 j hj
  obtain ⟨ha, hdiff, _, hSxy⟩ := hXY.2.2.2 j hj
  have hx' := ratio_norm_bounds (hx.trans hδ)
  have hy' := ratio_norm_bounds (hy.trans hδ)
  have hx0 : 1 + zx ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (95 / 96 : ℝ)).trans_le hx'.1)
  have hy0 : 1 + zy ≠ 0 := norm_pos_iff.mp ((by norm_num : 0 < (95 / 96 : ℝ)).trans_le hy'.1)
  have hv : ‖zy - zx‖ ≤ a j := by
    rw [norm_sub_rev]
    exact ((le_add_of_nonneg_left (norm_nonneg ((X.history j).1 - (Y.history j).1))).trans
      (le_add_of_nonneg_right (norm_nonneg (X.outgoing j - Y.outgoing j)))).trans hdiff
  refine ⟨hSx, hSy, hSxy, hx0, hy0, ha, max_le hx'.2 hy'.2, ?_⟩
  calc
    _ ≤ (97 / 96 : ℝ) * a j + a j := add_le_add (mul_le_mul_of_nonneg_right hy'.2 ha) hv
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- If surviving paired lines and residual entries use a common larger
ordinary field ratio, the excess ratio enters only the contracted-leg
parameter of the canonical branching weight. Retained legs keep their
original outgoing conversion. -/
theorem item5_sineBranchWeight_mul_pairRatio {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (a θ lam u : ℝ) (hu : 0 ≤ u) :
    sineBranchWeight d a (Real.sqrt u * θ) lam =
      u ^ d.pairs * sineBranchWeight d a θ lam := by
  have hpow : Real.sqrt u ^ (d.pairs + d.pairs) = u ^ d.pairs := by
    rw [pow_add, ← mul_pow, Real.mul_self_sqrt hu]
  unfold sineBranchWeight
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sineBranch_capacity_sum, hpow]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3
