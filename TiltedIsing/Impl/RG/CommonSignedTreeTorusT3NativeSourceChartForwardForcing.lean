-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import TiltedIsing.Impl.RG.CriticalFlowBallCoordinates
import Mathlib.Tactic

/-! # The force recovered from the forward matched recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Complex
open scoped ComplexConjugate

/-- The full weighted forcing of the given matched solution is bounded at
every depth by its coordinate norm times the mass transport constant plus the
decay ratio. Reality is needed to recover the complex quartic from its real
increment. The bound is on the literal sampled recursion of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. -/
theorem sampledForcing_weighted_norm_le_of_forward
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    criticalFlowHistoryWeight j *
      ‖jetFlowLocalEncode (sourceSampledCausalCriticalBeta T.native T.compensated T.history j)‖ ≤
        (2 + criticalTailRatio) * ‖T.coordinates‖ := by
  let B := sourceSampledCausalCriticalBeta T.native T.compensated T.history j
  let r := criticalTailRatio
  let M := ‖T.coordinates‖
  let q := T.history.q
  have hr : 0 ≤ r := criticalTailRatio_pos.le
  have hq (n : ℕ) : ‖q n‖ ≤ r ^ n * M :=
    criticalHistoryQuadratic_le T.coordinates n
  have hν : ‖B.nu‖ ≤ r ^ j * ((2 + r) * M) := by
    have he : B.nu = (q (j + 1)).1 - (2 : ℝ) • (q j).1 := by
      rw [(hT.forward j).1]
      abel
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ r ^ (j + 1) * M + 2 * (r ^ j * M) :=
        add_le_add ((norm_fst_le _).trans (hq _))
          (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hq _)) (by norm_num))
      _ = _ := by rw [pow_succ]; ring
  have hv : ‖B.slope‖ ≤ r ^ j * ((2 + r) * M) := by
    have he : (fun wa : Fin 2 × Fin 2 => B.slope wa.1 wa.2) =
        (q (j + 1)).2 - (q j).2 := by
      rw [(hT.forward j).2.1]
      abel
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro w
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro a
    change ‖(fun wa : Fin 2 × Fin 2 => B.slope wa.1 wa.2) (w, a)‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖(q (j + 1)).2 - (q j).2‖ := norm_le_pi_norm _ _
      _ ≤ r ^ (j + 1) * M + r ^ j * M :=
        (norm_sub_le _ _).trans (add_le_add ((norm_snd_le _).trans (hq _))
          ((norm_snd_le _).trans (hq _)))
      _ ≤ r ^ (j + 1) * M + 2 * (r ^ j * M) :=
        add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
      _ = _ := by rw [pow_succ]; ring
  have hB := (sourceSampledCausalCriticalBeta_real T.native T.compensated T.history
    hT.endpoint_real hT.history_real j).2.2
  change conj B.quartic = B.quartic at hB
  have hreal : (B.quartic.re : ℂ) = B.quartic := by
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hB
      simp only [Complex.conj_im] at hi
      simp only [Complex.ofReal_im]
      linarith
  have hquartic : ‖B.quartic‖ ≤ r ^ j * ((2 + r) * M) := by
    have he := (hT.forward j).2.2
    change criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 (j + 1) -
      criticalHistoryQuartic T.initialReadout.quartic.re T.coordinates.2.2 j = B.quartic.re at he
    rw [criticalHistoryQuartic_step] at he
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs, ← he]
    apply (criticalHistoryIncrement_abs_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
    exact ((norm_snd_le T.coordinates.2).trans (norm_snd_le T.coordinates)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have h : ‖jetFlowLocalEncode B‖ ≤ r ^ j * ((2 + r) * M) :=
    max_le hν (max_le hv hquartic)
  calc
    _ ≤ criticalFlowHistoryWeight j * (r ^ j * ((2 + r) * M)) :=
      mul_le_mul_of_nonneg_left h (criticalFlowHistoryWeight_positive j).le
    _ = _ := by rw [← mul_assoc, criticalFlowHistoryWeight_mul_ratio, one_mul]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
