-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMomentPlanePairing
import TiltedIsing.Impl.RG.GaussianUVSpatialMomentWeight
import Mathlib.Tactic

/-! # The pair weight supplies the spatial first moment -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference GMT20Parameters

theorem packet8UVMoment_of_orderSummability_and_weightedKernel
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (hOrder : ∀ a b, ∀ᵐ z ∂(volume : Measure Momentum),
      Summable (fun j => (g : ℂ)^j * coeff d a b j z))
    (hWeighted : ∀ a b, Integrable (fun z : Momentum =>
      ((1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
        Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z))) *
        ‖kernel d a b z‖)) :
    Moment d := by
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hc : 0 < d.c' := d.limits.1
  have hcoeff : ∀ a b j, AEStronglyMeasurable (coeff d a b j) volume := by
    intro a b j
    change AEStronglyMeasurable
      (d.limits.2.2.choose_spec.choose (packet8ChiralitySign a)
        (packet8ChiralitySign b) j) volume
    exact d.limits.2.2.choose_spec.choose_spec.2.1
      (packet8ChiralitySign a) (packet8ChiralitySign b) j
  have hkernelMeas (a b : Bool) : AEStronglyMeasurable (kernel d a b) volume := by
    unfold kernel
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n z => ∑ j ∈ Finset.range n, (g : ℂ)^j * coeff d a b j z)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
        aestronglyMeasurable_const.mul (hcoeff a b j))) ?_
    filter_upwards [hOrder a b] with z hz
    exact hz.hasSum.tendsto_sum_nat
  intro a b
  refine ⟨hOrder a b, ?_⟩
  constructor
  · apply (hWeighted a b).mono' (hkernelMeas a b)
    filter_upwards with z
    have hw : 1 ≤ (1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
        Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z)) := by
      have hx : 0 ≤ packet8UVLengthUnit D * planeNorm z :=
        mul_nonneg hs.le (planeNorm_nonneg z)
      have hpoly : 1 ≤ (1 + packet8UVLengthUnit D * planeNorm z) ^ 2 := by
        nlinarith [sq_nonneg (packet8UVLengthUnit D * planeNorm z)]
      exact one_le_mul_of_one_le_of_one_le hpoly
        (Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _)))
    calc
      ‖kernel d a b z‖ = 1 * ‖kernel d a b z‖ := by ring
      _ ≤ ((1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
          Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z))) *
          ‖kernel d a b z‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  · let W : Momentum → ℝ := fun z =>
      (1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
        Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z))
    have hscale := (hWeighted a b).const_mul (packet8UVLengthUnit D)⁻¹
    refine hscale.mono' (continuous_norm.aestronglyMeasurable.mul
      (hkernelMeas a b).norm) ?_
    filter_upwards with z
    have hsp := packet8UVPairWeight_controls_spatialNorm D hc z
    have hnonneg : 0 ≤ ‖z‖ * ‖kernel d a b z‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    change |‖z‖ * ‖kernel d a b z‖| ≤ _
    rw [abs_of_nonneg hnonneg]
    calc
      ‖z‖ * ‖kernel d a b z‖ ≤
          (packet8UVLengthUnit D)⁻¹ * W z * ‖kernel d a b z‖ :=
        mul_le_mul_of_nonneg_right (by simpa [W] using hsp) (norm_nonneg _)
      _ = (packet8UVLengthUnit D)⁻¹ * (W z * ‖kernel d a b z‖) := by ring

end TiltedIsing.Impl.RG.Weak51.UVPairDraft

end
