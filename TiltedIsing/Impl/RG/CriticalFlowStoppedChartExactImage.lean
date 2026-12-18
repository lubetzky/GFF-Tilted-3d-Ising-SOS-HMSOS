-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartCover
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart

public section

namespace TiltedIsing.Impl.RG

open Lozenge Set Transfer

/-- The image of the selected exact-zero weight curve contains uniform
neighborhoods of the prescribed free log weights. Its zero-jet weight
witnesses nonemptiness whenever the density set is nonempty. -/
theorem coefficientRgFixedZeroExactImage_logCover
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (hNonempty : Q.Nonempty)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hWeights : W.weights = Set.range
      (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose_spec.choose) :
    W.weights.Nonempty ∧ ∃ r > (0 : ℝ), ∀ ρ ∈ Q,
      Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)) r ⊆
        interior (coefficientRgLogLiquidCoordinates '' W.weights) := by
  let G := coefficientRgFixedZeroExactChart_of_isCompact Q hQ
  let ω := G.choose_spec.choose_spec.choose
  obtain ⟨ρ₀, hρ₀⟩ := hNonempty
  have hRadius : 0 < G.choose := G.choose_spec.choose
  have hMem (x : Q × Metric.closedBall (0 : ℂ) G.choose) : ω x ∈ W.weights := by
    rw [hWeights]
    exact Set.mem_range_self x
  refine ⟨⟨_, hMem (⟨ρ₀, hρ₀⟩, ⟨0, Metric.mem_closedBall_self hRadius.le⟩)⟩, ?_⟩
  obtain ⟨a, ha, hGeometry⟩ := G.choose_spec.choose_spec.choose_spec.2.2
  let s : {v : ℝ // 0 < v} := ⟨a, ha⟩
  refine coefficientRgFixedZeroLogCover_of_symbolChart Q hQ W
    (ε := a * s.val * s.val) (by positivity) ?_
  intro ρ hρ z hz
  let y : DressedSourceParameter s.val a := ⟨(z / (s.val : ℂ), 0), by
    have hsmall : ‖z‖ / s.val ≤ a * s.val :=
      (div_le_iff₀ s.property).mpr hz.le
    simpa [physicalChartParameterNorm, norm_div, Complex.norm_real, Real.norm_of_nonneg s.property.le,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg z) s.property.le)] using hsmall⟩
  have hzy : (s.val : ℂ) * y.val.1 = z := by
    change (s.val : ℂ) * (z / (s.val : ℂ)) = z
    rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr s.property.ne')]
  obtain ⟨_, _, hTrial⟩ := hGeometry s a le_rfl ha le_rfl
  obtain ⟨z', hz', hy, hPoint, _⟩ := hTrial ⟨ρ, hρ⟩ y
  let w := ω (⟨ρ, hρ⟩, z')
  let A := kasteleynDressedDispersionSourceData w
  let D := dressedSourceSetupAt A s y.val hy
  have hValue : D.D.μ (physicalDispersionPlusPoint D) = (s.val : ℂ) * y.val.1 :=
    (physicalParameterLocalInverseData D.D D.p0 D.hp0).rightInverse _ hy
  change physicalDispersionPlusPoint D =
    physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ) at hPoint
  rw [hPoint, hzy] at hValue
  exact ⟨w, hMem _, (kasteleynBareDispersion_plane w _).symm.trans hValue⟩

end TiltedIsing.Impl.RG
