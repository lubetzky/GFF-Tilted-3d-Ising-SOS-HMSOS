-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberBudgetAssembly
public import TiltedIsing.Impl.Interface.FirstFiberIncidence
public import TiltedIsing.Impl.Interface.RemovedFaces

/-! # The uniform first-fiber budget, reduced to an activity estimate

Eq. (3.24) [`eq:interface-first-budget`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. All geometric and numerical inputs
below are discharged. The only premise of the reduction is an activity estimate, uniformly in the
quotient and reference; `interfacePositiveBudget_uniformFirstFiber` (`FirstFiberUniformBudget.lean`)
supplies it.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris

/-- Explicit uniformity reduction: the absolute constant is 306 and the
threshold is `max tA 128`, independent of the reference. Required arrows
may be bounded by the full two-square footprint count.
`interfacePositiveBudget_uniformFirstFiber` supplies `hactivity` from the quotient activity
estimate. -/
theorem interfacePositiveBudget_uniformFirstFiber_of_activityBound
    (tA : ℝ)
    (hactivity : ∀ t : ℝ, tA ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientReferenceFace Q S)),
      ∀ D ∈ interfaceFirstBudgetSupports Q S W,
        quotientDefectActivity t Q S (D : Set _) ≤ ENNReal.ofReal
          (2 * Real.exp (2 * Real.exp (-t / 64) *
            interfaceFirstBudgetFootprintCount Q S W D - t * D.card))) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientReferenceFace Q S)),
      interfaceFirstBudgetSum t Q S W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  classical
  refine ⟨306, max tA 128, by norm_num, ?_⟩
  intro t ht Q S W
  have hA := hactivity t ((le_max_left _ _).trans ht) Q S W
  have h := interfaceFirstBudgetSum_le_uniformRate_of_activity_and_arrowBudget t 25
    ((le_max_right _ _).trans ht) Q S W
    (fun D => interfaceFirstBudgetFootprintCount Q S W D) hA ?_
  · norm_num at h ⊢
    exact h
  · intro F hF
    have hcompat := (Finset.mem_filter.mp hF).2
    exact_mod_cast compatible_interfaceFirstBudgetFootprintCount_sum_le Q S W F hcompat

end TiltedIsing.Impl.Interface

/-!
## Related modules

All under `TiltedIsing/Impl/Interface/`:

* `RemovedFaces.lean`: `interfacePositiveBudget_removedFacesInW`. If every lower component
 footprint lies in `W`, every oriented reference face removed in forming the lower SOS output lies
 in `W`. A removed face is removed either by an outer family member or by an inner member after
 surviving to the intermediate surface; in the latter case its unchanged singleton carrier belongs
 to the carried footprint.
* `FirstFiberPatchBudget.lean`: physical-orbit projection, finite column patch with cardinality at
 most `|W|`, reference-dot witness, support inclusion and family-sum comparison.
* `FirstFiberSupportCount.lean`: the `|W| 64^m` support count and the support-energy bound with
 absolute constants 256 and 128.
* `FirstFiberIncidence.lean`: at most 25 full two-square footprints through one reference face
 orbit, and the corresponding compatible-family sum.
* `FirstFiberBudgetAssembly.lean`: the finite-gas assembly, retaining the actual activities on the
 left, with rate `2*K+256`.
* This module: the uniform reduction, with constant 306 and threshold `max tA 128`.
* `FirstFiberUniformBudget.lean`: `interfacePositiveBudget_uniformFirstFiber`, which supplies the
 activity bound from `quotientOneStep_estimates_node`, and `interfaceFirstBudget`, eq. (3.24)
 [`eq:interface-first-budget`] for each fixed reference.

The premise of the reduction uses the full footprint count in `W`. For an allowed support its
entire footprint lies in `W`; its count also bounds every required reference-arrow subset of that
footprint.
-/
