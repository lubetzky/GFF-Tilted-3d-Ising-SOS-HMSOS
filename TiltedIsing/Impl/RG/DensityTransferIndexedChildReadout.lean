-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
public import TiltedIsing.Impl.Reference.ContinuumIncomingLimit
public import TiltedIsing.Impl.Reference.SelectedOrdinaryHistoryPlane
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import Mathlib.Tactic

/-! # Fourier readouts on finite history carriers -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem p8IndexedSamplingPhase_continuous_left (x : ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ => o4WardSamplingPhase p x) := by
  unfold o4WardSamplingPhase momentumPairing
  fun_prop

/-- The normalized Fourier readout of a history measure on any finite
retained-coordinate carrier. -/
@[expose] noncomputable def p8IndexedFourierChildReadout {I : Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace I]
    (μ : VectorMeasure (I → ℝ × ℝ) ℂ) (p : I → ℝ × ℝ) : ℂ :=
  ∫ᵛ x, ∏ i, o4WardSamplingPhase (p i) (x i)
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Total-variation convergence of a fixed history measure implies
convergence of its Fourier readout when the retained momenta move. -/
theorem p8IndexedFourierChildReadout_tendsto {I : Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace I]
    (U : ℝ → VectorMeasure (I → ℝ × ℝ) ℂ)
    (Uplane : VectorMeasure (I → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (U L).variation] [IsFiniteMeasure Uplane.variation]
    (hU : Tendsto (fun L => VectorMeasure.etvDist (U L) Uplane) atTop (𝓝 0))
    (p : ℝ → I → ℝ × ℝ) (pplane : I → ℝ × ℝ)
    (hp : ∀ i, Tendsto (fun L => p L i) atTop (𝓝 (pplane i))) :
    Tendsto (fun L => p8IndexedFourierChildReadout (U L) (p L)) atTop
      (𝓝 (p8IndexedFourierChildReadout Uplane pplane)) := by
  classical
  let F (L : ℝ) (x : I → ℝ × ℝ) :=
    ∏ i, o4WardSamplingPhase (p L i) (x i)
  let f (x : I → ℝ × ℝ) :=
    ∏ i, o4WardSamplingPhase (pplane i) (x i)
  have hF (L : ℝ) : Measurable (F L) := by
    apply Finset.measurable_prod
    intro i hi
    exact (o4WardSamplingPhase_continuous (p L i)).measurable.comp
      (measurable_pi_apply i)
  have hbound (L : ℝ) (x : I → ℝ × ℝ) : ‖F L x‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_rfl]
  have hlim (x : I → ℝ × ℝ) : Tendsto (fun L => F L x) atTop (𝓝 (f x)) := by
    apply tendsto_finsetProd Finset.univ
    intro i hi
    exact (p8IndexedSamplingPhase_continuous_left (x i)).continuousAt.tendsto.comp (hp i)
  exact tendsto_receivingIntegral_of_variation (μ := Uplane) U hU F f
    (Filter.Eventually.of_forall hF)
    (show ∀ᶠ L : ℝ in atTop, ∀ x, ‖F L x‖ ≤ 1 from
      Filter.Eventually.of_forall fun L x => hbound L x)
    (ae_of_all Uplane.variation hlim)

end TiltedIsing.Impl.Reference.Packet7R1

end
