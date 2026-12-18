-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Conditioning a locally convergent law on a cylinder

The conditioning step in `lem:physical-reconstruction#finite-patch-limit`,
the proof of Lemma 6.15 [`lem:physical-reconstruction`].  A cylinder in the finite-coordinate topology is
clopen, so restricting finite measures to it is continuous for weak convergence; positivity of
the limiting cylinder probability then permits normalization.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

namespace TiltedIsing.Impl.Transfer

/-- The bounded continuous indicator of a clopen conditioning event, with values in `ℝ≥0`. -/
noncomputable def clopenIndicatorNN {Ω : Type*} [TopologicalSpace Ω]
    (A : Set Ω) (hA : IsClopen A) : Ω →ᵇ NNReal where
  toFun := A.indicator (fun _ => (1 : NNReal))
  continuous_toFun := continuous_indicator (by simp [hA]) continuous_const.continuousOn
  map_bounded' := ⟨1, fun x y => by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [hx, hy, NNReal.dist_eq]⟩

/-- The probability law conditioned on a measurable event of positive probability. -/
noncomputable def conditionProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty Ω] (μ : ProbabilityMeasure Ω) (A : Set Ω) : ProbabilityMeasure Ω :=
  μ.toFiniteMeasure.restrict A |>.normalize

private theorem testAgainstNN_restrict {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (A : Set Ω) (hA : IsClopen A) (f : Ω →ᵇ NNReal) :
    (μ.toFiniteMeasure.restrict A).testAgainstNN f =
      μ.toFiniteMeasure.testAgainstNN (f * clopenIndicatorNN A hA) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.testAgainstNN_coe_eq, FiniteMeasure.testAgainstNN_coe_eq]
  change ∫⁻ x, f x ∂((μ.toFiniteMeasure : Measure Ω).restrict A) = _
  rw [← lintegral_indicator (IsOpen.measurableSet hA.2)]
  congr 1
  funext x
  by_cases hx : x ∈ A <;> simp [clopenIndicatorNN, hx]

/-- Conditioning preserves weak convergence when the conditioning cylinder is clopen and has
positive limiting probability (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem tendsto_conditionProbabilityMeasure_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Nonempty Ω] {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (A : Set Ω) (hA : IsClopen A)
    (hpos : 0 < μ A) :
    Tendsto (fun n => conditionProbabilityMeasure (μs n) A) atTop
      (𝓝 (conditionProbabilityMeasure μ A)) := by
  have hfinite : Tendsto (fun n => (μs n).toFiniteMeasure) atTop
      (𝓝 μ.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hμ
  have hrestricted : Tendsto (fun n => (μs n).toFiniteMeasure.restrict A) atTop
      (𝓝 (μ.toFiniteMeasure.restrict A)) := by
    rw [FiniteMeasure.tendsto_iff_forall_toWeakDualBCNN_tendsto]
    intro f
    change Tendsto (fun n => ((μs n).toFiniteMeasure.restrict A).testAgainstNN f) atTop
      (𝓝 ((μ.toFiniteMeasure.restrict A).testAgainstNN f))
    have heval := (FiniteMeasure.tendsto_iff_forall_toWeakDualBCNN_tendsto.mp hfinite)
      (f * clopenIndicatorNN A hA)
    change Tendsto (fun n => (μs n).toFiniteMeasure.testAgainstNN
      (f * clopenIndicatorNN A hA)) atTop
      (𝓝 (μ.toFiniteMeasure.testAgainstNN (f * clopenIndicatorNN A hA))) at heval
    have hconv := heval.congr' (Filter.Eventually.of_forall fun n =>
      (testAgainstNN_restrict (μs n) A hA f).symm)
    rw [← testAgainstNN_restrict (μ := μ) A hA f] at hconv
    exact hconv
  have hnonzero : μ.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact ne_of_gt hpos
  exact FiniteMeasure.tendsto_normalize_of_tendsto hrestricted hnonzero

/-! ### Statement — cylinder conditioning convergence

Lean statement, verbatim:

```lean
theorem tendsto_conditionProbabilityMeasure_of_tendsto
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Nonempty Ω] {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hμ : Tendsto μs atTop (𝓝 μ)) (A : Set Ω) (hA : IsClopen A)
    (hpos : 0 < μ A) :
    Tendsto (fun n => conditionProbabilityMeasure (μs n) A) atTop
      (𝓝 (conditionProbabilityMeasure μ A))
```

- Raw local convergence: `hμ`.
- The conditioning event is a cylinder: `A` with the clopen-cylinder hypothesis `hA`.
- Positive limiting probability: `hpos`.
- Conditioned laws converge: the conclusion.

Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]. -/

end TiltedIsing.Impl.Transfer

end
