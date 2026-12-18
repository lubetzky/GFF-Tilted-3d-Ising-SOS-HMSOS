-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.Tactic

/-! # Total variation controls the signed Fourier readout of the ordinary UV leaves -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem norm_fourierPair_sub_le_etvDist
    {X : Type*} [MeasurableSpace X] (μ ν : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (f : X → ℂ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    ‖(∫ᵛ x, f x ∂[B; μ]) - ∫ᵛ x, f x ∂[B; ν]‖ ≤
      (VectorMeasure.etvDist μ ν).toReal := by
  intro B
  have hμ : μ.Integrable f :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  have hν : ν.Integrable f :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hbound)
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  let finiteDifference : IsFiniteMeasure (μ - ν).variation :=
    isFiniteMeasure_of_le (μ.variation + ν.variation) VectorMeasure.variation_sub_le
  rw [← VectorMeasure.integral_sub_vectorMeasure hμ hν]
  refine (VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ - ν)
    (B := B) (C := 1) (Eventually.of_forall hbound)).trans ?_
  rw [one_mul]
  exact mul_le_of_le_one_left (by positivity) hB

/-- The signed UV leaf symbol has a total-variation error bound for every
momentum tuple. The factorial number of labelled orderings is kept as
a finite sum at the fixed leaf degree (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3ContinuumEndpointSymbol_sub_le_etvDist
    (U V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ)
    (hU : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks U n b).variation)
    (hV : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks V n b).variation) :
    ‖o4ContinuumEndpointSymbol U n α q - o4ContinuumEndpointSymbol V n α q‖ ≤
      ∑ π : Equiv.Perm (Fin (n+1)), (VectorMeasure.etvDist
        (referencePlanar_endpointMarks U n (α ∘ π))
        (referencePlanar_endpointMarks V n (α ∘ π))).toReal := by
  classical
  unfold o4ContinuumEndpointSymbol
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => ?_)
  rw [← mul_sub, norm_mul]
  have hsign : ‖(π.sign : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  rw [hsign, one_mul]
  let f (x : Fin (n+1) → ℝ × ℝ) :=
    ∏ i, o4WardSamplingPhase (jetLabelSign (α (π i)) • q (π i)) (x i)
  have hf : Measurable f := Finset.measurable_prod _ fun i _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp (measurable_pi_apply i)
  let μ := referencePlanar_endpointMarks U n (α ∘ π)
  let ν := referencePlanar_endpointMarks V n (α ∘ π)
  let _ : IsFiniteMeasure μ.variation := hU _
  let _ : IsFiniteMeasure ν.variation := hV _
  exact norm_fourierPair_sub_le_etvDist μ ν f hf
    (fun x => by simp [f, norm_prod, o4WardSamplingPhase_norm])

/-- At fixed degree, convergence of the pinned measures in variation
gives uniform convergence of the signed UV leaf symbols. In particular
the momenta may move with the period along the retained grid. -/
theorem packet7C3ContinuumEndpointSymbol_tendstoUniformly_of_etvDist
    {ι : Type*} (l : Filter ι)
    (U : ι → ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+1) → Fin 4)
    (hU : ∀ᶠ i in l, ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks (U i) n b).variation)
    (hV : ∀ b, IsFiniteMeasure (referencePlanar_endpointMarks V n b).variation)
    (hLim : ∀ b, Tendsto (fun i =>
      VectorMeasure.etvDist (referencePlanar_endpointMarks (U i) n b)
        (referencePlanar_endpointMarks V n b)) l (𝓝 0)) :
    TendstoUniformly (fun i => o4ContinuumEndpointSymbol (U i) n α)
      (o4ContinuumEndpointSymbol V n α) l := by
  classical
  have hsum : Tendsto (fun i => ∑ π : Equiv.Perm (Fin (n+1)), (VectorMeasure.etvDist
      (referencePlanar_endpointMarks (U i) n (α ∘ π))
      (referencePlanar_endpointMarks V n (α ∘ π))).toReal) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero, ENNReal.toReal_zero, Function.comp_apply] using
      tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (n+1)))) (fun π _ =>
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hLim (α ∘ π)))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hU, hsum.eventually (gt_mem_nhds hε)] with i hi hsmall q
  rw [dist_comm, dist_eq_norm]
  exact (packet7C3ContinuumEndpointSymbol_sub_le_etvDist (U i) V n α q hi hV).trans_lt hsmall

end TiltedIsing.Impl.Reference
