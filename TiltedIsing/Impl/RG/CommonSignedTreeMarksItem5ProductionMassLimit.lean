-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ContractObservations
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteMarkedStatement

import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-! # Pass the summed-anchor bounds to pointwise production limits -/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_jointSectorMass_lowerSemicontinuous (κ b s : ℝ) (n m : ℕ) :
    LowerSemicontinuous (fun K : SourceWord → Raw => jointSectorMass K κ b s n m) := by
  unfold jointSectorMass
  apply lowerSemicontinuous_iSup
  intro u
  apply lowerSemicontinuous_tsum
  intro e
  apply lowerSemicontinuous_tsum
  intro a
  apply lowerSemicontinuous_tsum
  intro x
  have hp : Continuous (fun K : SourceWord → Raw => K (List.ofFn e.val) n a x) :=
    (continuous_apply x).comp ((continuous_apply a).comp
      ((continuous_apply n).comp (continuous_apply (List.ofFn e.val))))
  exact (ENNReal.continuous_ofReal.comp
    ((((hp.norm.mul_const _).mul_const _).mul_const _).mul_const _)).lowerSemicontinuous

/-- The sector bound passes to pointwise limits on the common cutoff,
retaining the supremum of the pinned source masses. -/
theorem item5_jointSectorMass_le_of_pointwise_limit
    (KF : Item5Cutoff → SourceWord → Raw) (K : SourceWord → Raw)
    (κ b s : ℝ) (n m : ℕ) {cap : ENNReal}
    (hKF : ∀ F, jointSectorMass (KF F) κ b s n m ≤ cap)
    (hlim : ∀ e k a x, Tendsto (fun F => KF F e k a x) Item5Cutoff.exhaustion (𝓝 (K e k a x))) :
    jointSectorMass K κ b s n m ≤ cap := by
  have h := (item5_jointSectorMass_lowerSemicontinuous κ b s n m).isClosed_preimage cap
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  exact h.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun a =>
      tendsto_pi_nhds.mpr fun x => hlim e k a x)
    (Eventually.of_forall hKF)

/-- Pass the bound on the entire degree sum to the production limit.
Every degree keeps its own supremum over the physical source anchor. -/
theorem item5_sum_jointSectorMass_le_of_pointwise_limit
    (KF : Item5Cutoff → SourceWord → Raw) (K : SourceWord → Raw)
    (κ b s : ℝ) (m : ℕ) {cap : ENNReal}
    (hKF : ∀ F, (∑' n, jointSectorMass (KF F) κ b s n m) ≤ cap)
    (hlim : ∀ e k a x, Tendsto (fun F => KF F e k a x) Item5Cutoff.exhaustion (𝓝 (K e k a x))) :
    (∑' n, jointSectorMass K κ b s n m) ≤ cap := by
  have h := (lowerSemicontinuous_tsum fun n => item5_jointSectorMass_lowerSemicontinuous κ b s n m)
    |>.isClosed_preimage cap
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  exact h.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun a =>
      tendsto_pi_nhds.mpr fun x => hlim e k a x)
    (Eventually.of_forall hKF)

/-- Project the all-degree remainder estimate from the signed common
cutoffs onto the actual production comparison. -/
theorem Item5Observation.productionRemainderMass_le_of_finite_and_limits
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j m : ℕ)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (κ b : ℝ) (hb : 0 ≤ b) {cap : ENNReal} :
    let s := infraredScale D.shell (j + 1)
    (∀ F : Item5Cutoff, (∑' n, jointSectorMass
      (finiteMassKernel X.toPrimitive Y.toPrimitive F.1 F.2 hValid j 1) κ b s n m) ≤ cap) →
    (∀ e n a x, Tendsto (fun F : Item5Cutoff =>
      finite Y.toPrimitive F.1 F.2 j (.remainder e n a x) -
        finite X.toPrimitive F.1 F.2 j (.remainder e n a x))
      Item5Cutoff.exhaustion
      (𝓝 (production Y.toPrimitive j (.remainder e n a x) -
        production X.toPrimitive j (.remainder e n a x)))) →
    (∑' n, jointSectorMass (item5Difference (Y.sourcedRemainder j) (X.sourcedRemainder j))
      κ b s n m) ≤ cap := by
  intro s hfinite hlim
  let KF (F : Item5Cutoff) := kernel (fun o =>
    finite Y.toPrimitive F.1 F.2 j o - finite X.toPrimitive F.1 F.2 j o) 1
  let MF (F : Item5Cutoff) := finiteMassKernel X.toPrimitive Y.toPrimitive F.1 F.2 hValid j 1
  have hnorm (F : Item5Cutoff) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖KF F e n a x‖ ≤ ‖MF F e n a x‖ := by
    cases e with
    | nil => exact le_rfl
    | cons e es =>
      let o := Item5Observation.remainder (e, es) n a x
      let E := expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o
      change ‖finite Y.toPrimitive F.1 F.2 j o - finite X.toPrimitive F.1 F.2 j o‖ ≤ ‖(E.mass : ℂ)‖
      have hE : 0 ≤ E.mass := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [← value_expandChronological X.toPrimitive Y.toPrimitive F.1 F.2 hValid j o,
        Complex.norm_real, Real.norm_of_nonneg hE]
      exact norm_sum_le _ _
  refine item5_sum_jointSectorMass_le_of_pointwise_limit KF _ κ b s m ?_ ?_
  · intro F
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans (hfinite F)
    unfold jointSectorMass
    refine iSup_mono fun u => ENNReal.tsum_le_tsum fun e =>
      ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hnorm F _ _ _ _) (by positivity))
          (Real.rpow_nonneg hs.le _))
        (pow_nonneg hs.le _))
      (Real.exp_nonneg _)
  · intro e n a x
    cases e with
    | nil =>
      change Tendsto (fun _ : Item5Cutoff => (0 : ℂ)) Item5Cutoff.exhaustion (𝓝 (0 - 0))
      rw [sub_self]
      exact tendsto_const_nhds
    | cons e es => exact hlim (e, es) n a x

end TiltedIsing.Impl.RG.Packet3
