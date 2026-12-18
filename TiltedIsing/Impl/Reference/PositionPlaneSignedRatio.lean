-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneRatioComparison
import TiltedIsing.Impl.Reference.PositionUniformPlacementLimit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Tactic

/-! # Uniform dependence of signed plane history factors on the ratio -/

public section

open Metric
open scoped Topology Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- A continuous signed evaluation of a fixed plane Wick matrix varies
uniformly with the guarded incoming ratio, independently of the placements. -/
theorem nativeSquarePlanarPlacement_signed_sub_le_of_ratio_close
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℕ} (χ ψ : Fin q → Bool)
    (d e : Fin q → List (Fin 2)) (F : Matrix (Fin q) (Fin q) ℂ → ℂ) (hF : Continuous F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ g g' : ℂ, ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ‖nativeStepRatio D g' j‖ ≤ 1/2 →
      ‖nativeStepRatio D g j - nativeStepRatio D g' j‖ ≤ δ →
      ∀ u v : Fin q → ℝ × ℝ,
      ‖F (nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e) -
        F (nativeSquarePlanarPlacementCovariance D g' j χ ψ u v d e)‖ ≤ ε := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  let s := c/2
  have hc : 0 < c := packet7InitialRadius_pos D
  have hr : 0 < r := by dsimp [r]; positivity
  let a (i k : Fin q) := (d i).count 0 + (e k).count 0
  let b (i k : Fin q) := (d i).count 1 + (e k).count 1
  let p (i k : Fin q) : ℂ := -(P.sqrtDisc : ℂ) / (s : ℂ) *
    (((s : ℂ)⁻¹)^((d i).length+(e k).length) * (-1 : ℂ)^(d i).length)
  choose M decay hM hDecay hDec using fun i k =>
    absorbedPlanarShell_coordinateDecay P hc (a i k) (b i k)
  let m (i k : Fin q) := ‖p i k‖ * (M i k * r^(1+(a i k+b i k)))
  have hm i k : 0 ≤ m i k := by
    dsimp only [m]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hM i k).le (pow_nonneg hr.le _))
  let C := ∑ i, ∑ k, m i k
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hm i k
  have hPlane g (hg : ‖nativeStepRatio D g j‖ ≤ 1/2) u v :
      ‖nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e‖ ≤ C := by
    refine (Matrix.norm_le_iff hC).2 fun i k => ?_
    refine le_trans ?_ ((Finset.single_le_sum (fun k _ => hm i k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ => hm i k) (Finset.mem_univ i)))
    change ‖(if χ i = ψ k then p i k *
      shellMultiPartial (shellInverseFourierInterpolation
        (P.shellMultiplier c j (nativeStepRatio D g j) (if χ i then 1 else -1)))
        (a i k,b i k) (s⁻¹ • (v k-u i)) else 0)‖ ≤ m i k
    by_cases hColor : χ i = ψ k
    · rw [ite_eq_left hColor, norm_mul]
      refine mul_le_mul_of_nonneg_left ((hDec i k j _ hg _ _).trans ?_) (norm_nonneg _)
      exact mul_le_of_le_one_right (mul_nonneg (hM i k).le (pow_nonneg hr.le _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hDecay i k).le) (Real.sqrt_nonneg _)))
    · simpa only [ite_eq_right hColor, norm_zero] using hm i k
  have : ProperSpace (Matrix (Fin q) (Fin q) ℂ) := pi_properSpace
  have hUniform := (isCompact_closedBall (0 : Matrix (Fin q) (Fin q) ℂ) (C+1))
    |>.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hFδ⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
  choose K hK hEntry using fun i k =>
    nativeSquarePlanarPlacementCovariance_sub_le_incomingRatio D j (d i) (e k)
  let A := 1 + ∑ i, ∑ k, K i k
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hK i k)
  have hAK (i k : Fin q) : K i k ≤ A := by
    have h₁ := Finset.single_le_sum (f := K i) (fun k _ => hK i k) (Finset.mem_univ k)
    have h₂ := Finset.single_le_sum (f := fun i => ∑ k, K i k)
      (fun i _ => Finset.sum_nonneg fun k _ => hK i k) (Finset.mem_univ i)
    dsimp only [A]
    linarith
  refine ⟨δ/(2*A), div_pos hδ (by positivity), ?_⟩
  intro g g' hg hg' hgdiff u v
  let U := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
  let V := nativeSquarePlanarPlacementCovariance D g' j χ ψ u v d e
  have hU : U ∈ closedBall (0 : Matrix (Fin q) (Fin q) ℂ) (C+1) :=
    mem_closedBall_zero_iff.mpr ((hPlane g hg u v).trans (by linarith))
  have hV : V ∈ closedBall (0 : Matrix (Fin q) (Fin q) ℂ) (C+1) :=
    mem_closedBall_zero_iff.mpr ((hPlane g' hg' u v).trans (by linarith))
  apply le_of_lt
  rw [← dist_eq_norm]
  refine hFδ U hU V hV ?_
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((Matrix.norm_le_iff (half_pos hδ).le).2 fun i k => ?_) (half_lt_self hδ)
  change ‖U i k - V i k‖ ≤ δ/2
  refine (hEntry i k g g' hg hg' χ ψ u v d e i k rfl rfl).trans ?_
  calc
    _ ≤ A * (δ/(2*A)) := mul_le_mul (hAK i k) hgdiff (norm_nonneg _) hA.le
    _ = δ/2 := by field_simp

end TiltedIsing.Impl.Reference.Packet7R1
