-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBMatchedCovariance

/-! # The initial relative covariance budget -/

public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- Both shell-zero controls bound the old-unit covariance difference.
This permits separate UV pairing ratios at the initial shell. -/
theorem packet8RouteB_relativePairing_zero_of_shellControls
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (hD : D.loc = .taylor)
    {κ c₁ cΓ M : ℝ} :
    let s := infraredScale D.shell 0
    JetKernelTreeShellControl (X.oldPair 0) κ s c₁ cΓ →
    JetKernelTreeShellControl (Y.oldPair 0) κ s c₁ cΓ →
    X.RelativePairing Y 0 κ c₁ cΓ M 2 := by
  intro s SX SY
  have hW x : 0 ≤ jetKernelOneStepLineWeight κ s x := Real.exp_nonneg _
  apply packet8RouteB_relativePairing_of_plainBounds X Y hD
  · intro _ l m F
    let f x := ‖(X.oldPair 0).value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    let g x := ‖(Y.oldPair 0).value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    have hfg (x : Pt) : F x ≤ g x + f x := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (hW x)
    have hSum := (SY.line_summable l m).add (SX.line_summable l m)
    have hF := Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (hW x)) hfg hSum
    refine ⟨hF, (hF.tsum_le_tsum hfg hSum).trans ?_⟩
    rw [Summable.tsum_add (SY.line_summable l m) (SX.line_summable l m)]
    exact (add_le_add (SY.line_bound l m) (SX.line_bound l m)).trans_eq (by ring)
  · intro _ l m
    have hEntry {B : Item5PrescribedExpansion D}
        (S : JetKernelTreeShellControl (B.oldPair 0) κ s c₁ cΓ) :
        ‖(B.oldPair 0).value l m‖ ≤ cΓ * s * s ^ (l.1.2.order + m.1.2.order) := by
      letI := S.normedGroup
      letI := S.innerSpace
      rw [S.gram]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul (S.left_bound l)
        (S.right_bound m) (norm_nonneg _) (by positivity [S.scale_pos])).trans_eq ?_)
      calc
        _ = (Real.sqrt (cΓ * s)) ^ 2 * (s ^ l.1.2.order * s ^ m.1.2.order) := by ring
        _ = _ := by rw [Real.sq_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le), pow_add]
    exact (norm_sub_le ..).trans ((add_le_add (hEntry SY) (hEntry SX)).trans_eq (by ring))

end TiltedIsing.Impl.RG.Packet3
