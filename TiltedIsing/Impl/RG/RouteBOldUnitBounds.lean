-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBMatchedCovariance

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth
import Mathlib.Tactic

/-! # Old-unit relative pairing costs on the Taylor chart -/

public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- Restore old units in the weighted line and entry estimates. The
reciprocal difference is charged to the incoming ratio at the same shell. -/
theorem packet8RouteB_relativePairing_of_preparedDifference {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (hD : D.loc = .taylor) (j : ℕ)
    {κ c₁ cΓ M d : ℝ}
    (hX : ‖(X.history j).2‖ ≤ 1/2) (hY : ‖(Y.history j).2‖ ≤ 1/2)
    (S : JetKernelTreeShellControl (X.toPrimitive.paired j) κ
      (infraredScale D.shell j) c₁ cΓ)
    (hLine : let s := infraredScale D.shell j
      ∀ l m : JetLeg, let A x :=
          ‖(Y.toPrimitive.paired j).value (l, x) (m, 0) -
            (X.toPrimitive.paired j).value (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight κ s x
        Summable A ∧ (∑' x, A x) ≤ (d * c₁ / s) * s ^ (l.2.order + m.2.order))
    (hEntry : let s := infraredScale D.shell j
      ∀ l m, ‖(Y.toPrimitive.paired j).value l m - (X.toPrimitive.paired j).value l m‖ ≤
        (d * cΓ * s) * s ^ (l.1.2.order + m.1.2.order)) :
    X.RelativePairing Y j κ c₁ cΓ M
      (2 * d + 4 * ‖(X.history j).2 - (Y.history j).2‖) := by
  let s := infraredScale D.shell j
  let u := (X.history j).2
  let v := (Y.history j).2
  have hne (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1 + z ≠ 0 := by
    apply norm_pos_iff.mp
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hInv (z : ℂ) (hz : ‖z‖ ≤ 1/2) : ‖(1+z)⁻¹‖ ≤ 2 :=
    (norm_inv_one_add_le z hz).trans (by linarith)
  have hDiff : ‖(1 + v)⁻¹ - (1 + u)⁻¹‖ ≤ 4 * ‖u - v‖ := by
    have h := item5_norm_invPower_sub_le (hne v hY) (hne u hX)
      (by norm_num : 0 ≤ (2 : ℝ)) (hInv v hY) (hInv u hX) 1
    norm_num [add_sub_add_left_eq_sub, norm_sub_rev v u] at h
    exact h
  let diff l m := (Y.toPrimitive.paired j).value l m - (X.toPrimitive.paired j).value l m
  have hPoint (l m : JetLeg × Pt) :
      ‖(Y.oldPair j).value l m - (X.oldPair j).value l m‖ ≤
        2 * ‖diff l m‖ + (4 * ‖u - v‖) * ‖(X.toPrimitive.paired j).value l m‖ := by
    rw [packet8RouteB_oldPair_sub X Y j l m (hne u hX) (hne v hY)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hInv v hY) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))
  apply packet8RouteB_relativePairing_of_plainBounds X Y hD
  · intro sk l m A
    let Δ x := ‖diff (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    let base x := ‖(X.toPrimitive.paired j).value (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x
    let B x := 2 * Δ x + (4 * ‖u - v‖) * base x
    have hW (x : Pt) : 0 ≤ jetKernelOneStepLineWeight κ s x := by
      unfold jetKernelOneStepLineWeight
      positivity
    have hAB (x : Pt) : A x ≤ B x := by
      dsimp only [A, B, Δ, base]
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hPoint (l, x) (m, 0)) (hW x)
    have hΔ : Summable Δ := (hLine l m).1
    have hbase : Summable base := S.line_summable l m
    have hB : Summable B := (hΔ.mul_left 2).add (hbase.mul_left _)
    have hA := Summable.of_nonneg_of_le
      (fun x => mul_nonneg (norm_nonneg _) (hW x)) hAB hB
    refine ⟨hA, (hA.tsum_le_tsum hAB hB).trans ?_⟩
    unfold B
    rw [Summable.tsum_add (hΔ.mul_left 2) (hbase.mul_left _), tsum_mul_left, tsum_mul_left]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hLine l m).2 (by norm_num))
      (mul_le_mul_of_nonneg_left (S.line_bound l m) (by positivity))).trans_eq ?_
    dsimp only [sk, s]
    ring
  · intro sk l m
    have hb := packet8RouteB_shellEntry_le S l m
    exact (hPoint l m).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hEntry l m) (by norm_num))
      (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq (by ring))

end TiltedIsing.Impl.RG.Packet3
