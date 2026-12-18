-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmDiagonalLaw

/-! # Conditioning limits of the actual complete-fiber diagonal laws
§6.2.3 [`sec:hmsos-rooting`]: the compact positive slope bound and the clopen-cylinder
case of portmanteau imply positive limiting Palm mass. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge Filter MeasureTheory Topology
noncomputable section
open scoped Classical

/-- Clopen-cylinder portmanteau, without separation assumptions on the
space of decorations (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalPalm_tendsto_measure_clopen
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Nonempty Ω] {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (A : Set Ω) (hA : IsClopen A) :
    Tendsto (fun n => μs n A) atTop (𝓝 (μ A)) := by
  have hfinite :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hμ
  have htest :=
    (FiniteMeasure.tendsto_iff_forall_toWeakDualBCNN_tendsto.mp hfinite)
      (clopenIndicatorNN A hA)
  change Tendsto
    (fun n => (μs n).toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA)) atTop
    (𝓝 (μ.toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA))) at htest
  have hindicator (ν : ProbabilityMeasure Ω) :
      ν.toFiniteMeasure.testAgainstNN (clopenIndicatorNN A hA) = ν A := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.testAgainstNN_coe_eq]
    change ∫⁻ x, ((A.indicator (fun _ => (1 : NNReal))) x : ENNReal)
      ∂((ν.toFiniteMeasure : Measure Ω)) = _
    have hfun : (fun x : Ω =>
        ((A.indicator (fun _ => (1 : NNReal)) x : NNReal) : ENNReal)) =
        A.indicator (fun _ => (1 : ENNReal)) := by
      funext x
      by_cases hx : x ∈ A <;> simp [hx]
    change (∫⁻ x, (fun x : Ω =>
      ((A.indicator (fun _ => (1 : NNReal)) x : NNReal) : ENNReal)) x
      ∂((ν.toFiniteMeasure : Measure Ω))) = _
    rw [hfun]
    rw [MeasureTheory.lintegral_indicator (IsOpen.measurableSet hA.2)]
    rw [MeasureTheory.setLIntegral_one]
    simp [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have hconv := htest.congr'
    (Filter.Eventually.of_forall fun n => hindicator (μs n))
  simpa only [hindicator] using hconv

/-- Local convergence of the actual decorated diagonal Gibbs laws preserves
horizontal-face conditioning. The limiting probability is derived from the
physical compact-slope bound, not assumed (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalPalm_conditioning_actual
    (β : ℝ) (hβ : 0 < β) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (n Θ₁ Θ₂ : ℕ → ℕ+)
    (hslope : ∀ k, (((Θ₁ k : ℕ) : ℝ)/(n k : ℕ),
      ((Θ₂ k : ℕ) : ℝ)/(n k : ℕ)) ∈ K)
    {Decoration : Type*} [TopologicalSpace Decoration]
    [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [OpensMeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    [Nonempty (PhysicalPalmDiagonalData Decoration)]
    (decorate : ∀ k, PhysicalHmsosDiagonalOrbit (n k) (Θ₁ k) (Θ₂ k) → Decoration)
    (μ : ProbabilityMeasure (PhysicalPalmDiagonalData Decoration))
    (hμ : Tendsto (fun k => physicalPalmDiagonalLaw β hβ (decorate k)) atTop (𝓝 μ)) :
    0 < μ (physicalPalmCylinder Decoration) ∧
    Tendsto (fun k => conditionProbabilityMeasure
      (physicalPalmDiagonalLaw β hβ (decorate k)) (physicalPalmCylinder Decoration))
      atTop (𝓝 (conditionProbabilityMeasure μ (physicalPalmCylinder Decoration))) := by
  obtain ⟨δ,hδ,hbound⟩ := physicalPalm_probability_lowerBound K hK
  have hconv := physicalPalm_tendsto_measure_clopen hμ
    (physicalPalmCylinder Decoration) physicalPalmCylinder_isClopen
  have hlower (k : ℕ) : (⟨δ,hδ.le⟩ : NNReal) ≤
      physicalPalmDiagonalLaw β hβ (decorate k) (physicalPalmCylinder Decoration) := by
    change δ ≤ ((physicalPalmDiagonalLaw β hβ (decorate k)
      (physicalPalmCylinder Decoration) : NNReal) : ℝ)
    have hcyl := congrArg ENNReal.toReal
      (physicalPalmDiagonalLaw_cylinder β hβ (decorate k))
    rw [ENNReal.toReal_ofReal (physicalPalm_probability β hβ (n k) (Θ₁ k) (Θ₂ k)).2.le] at hcyl
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hcyl
    simp only [ENNReal.coe_toReal] at hcyl
    rw [hcyl]
    exact hbound β hβ (n k) (Θ₁ k) (Θ₂ k) (hslope k)
  have hp : 0 < μ (physicalPalmCylinder Decoration) :=
    lt_of_lt_of_le (show (0 : NNReal) < ⟨δ,hδ.le⟩ from hδ)
      (ge_of_tendsto hconv (Filter.Eventually.of_forall hlower))
  exact ⟨hp,physicalPalm_conditioning_converges hμ hp⟩

end
end TiltedIsing.Impl.Transfer
