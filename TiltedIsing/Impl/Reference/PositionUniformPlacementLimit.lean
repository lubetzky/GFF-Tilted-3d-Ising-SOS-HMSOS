-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.LabelledDerivativeLineRate
import TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic

/-! # Uniform period limits on bounded differentiated placements -/

public section

open Filter Metric
open scoped Topology Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The signed placement covariance defect tends to zero on bounded lifts, uniformly
over the guarded incoming ratio. The estimate uses the nonzero images of each entry. -/
theorem eventually_nativeSquarePlacementCovariance_sub_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℕ}
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ g : ℂ, ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ u v : Fin q → ℝ × ℝ,
      (∀ i k, ‖(packet7InitialRadius D / 2)⁻¹ • (v k - u i)‖ ≤ B) →
      ‖nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e -
        nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e‖ ≤ ε := by
  classical
  choose K _ hK using fun i k => nativeOrdinaryOccurrenceJet_contract_sub_planar_le D (d i) (e k)
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hAt : Tendsto (fun L : ℝ => r*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
  have hInv : Tendsto (fun L => ((r*L)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hAt)
  have hEntry (i k : Fin q) :
      ∀ᶠ L : ℝ in atTop,
        K i k * r^(1+((d i).count 0+(e k).count 0+((d i).count 1+(e k).count 1))) *
          (32/(r*L)^2 * (1+16/(r*L)^2)) ≤ ε := by
    apply (tendsto_order.mp ?_).2 ε hε |>.mono fun _ h => h.le
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      (((hInv.const_mul 32).mul ((hInv.const_mul 16).const_add 1)).const_mul
        (K i k * r^(1+((d i).count 0+(e k).count 0+((d i).count 1+(e k).count 1)))))
  have hEntries := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hEntry i)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*B), hEntries]
    with L hL hBL hBound g hg u v hLift
  refine (Matrix.norm_le_iff hε.le).2 fun i k => ?_
  let x := (packet7InitialRadius D / 2)⁻¹ • (v k - u i)
  have hx : ‖x‖ ≤ L/2 := (hLift i k).trans (by linarith)
  have h₁ : |x.1| ≤ L/2 := (norm_fst_le x).trans hx
  have h₂ : |x.2| ≤ L/2 := (norm_snd_le x).trans hx
  exact (hK i k g j hg L hL (χ i) (ψ k) (u i) (v k) h₁ h₂).trans (hBound i k)

/-- Any continuous signed evaluation of a fixed placement matrix has the same
uniform period limit on bounded lifts. This applies to determinants and to the
BBF density, including its signed interpolation and tree lines. -/
theorem eventually_nativeSquarePlacement_signed_sub_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) {q : ℕ}
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (F : Matrix (Fin q) (Fin q) ℂ → ℂ) (hF : Continuous F)
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ g : ℂ, ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ u v : Fin q → ℝ × ℝ,
      (∀ i k, ‖(packet7InitialRadius D / 2)⁻¹ • (v k - u i)‖ ≤ B) →
      ‖F (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e) -
        F (nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e)‖ ≤ ε := by
  classical
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  let s := c/2
  have hc : 0 < c := by
    have h := packet7InitialRadius_half_pos D
    dsimp [c]
    linarith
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
  filter_upwards [eventually_nativeSquarePlacementCovariance_sub_le D j χ ψ d e B
    (min 1 (δ/2)) (lt_min zero_lt_one (half_pos hδ))] with L hL g hg u v hLift
  let A := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
  let V := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
  have hAV : ‖A - V‖ ≤ min 1 (δ/2) := hL g hg u v hLift
  have hV : ‖V‖ ≤ C := hPlane g hg u v
  have hA : ‖A‖ ≤ C+1 :=
    (norm_le_norm_sub_add A V).trans ((add_le_add (hAV.trans (min_le_left _ _)) hV).trans_eq (add_comm _ _))
  apply le_of_lt
  rw [← dist_eq_norm]
  apply hFδ A (mem_closedBall_zero_iff.mpr hA) V (mem_closedBall_zero_iff.mpr (by linarith))
  rw [dist_eq_norm]
  exact (hAV.trans (min_le_right 1 (δ/2))).trans_lt (half_lt_self hδ)

end TiltedIsing.Impl.Reference.Packet7R1
