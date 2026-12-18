-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB

/-! # Sampling of the joint C.3 field and source slots

The first fermion is the common translation anchor. The sample keeps
every labelled source slot and uses one filter on the joint tuple
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The joint sample in lattice coordinates, before field units and source
label weights are applied. -/
noncomputable def packet8RouteBSampledCoefficient (G : AdaptedInfraredCutoffData)
    (f m : ℕ) (hf : 2 ≤ f) (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (y : Fin (f+m-1+1) → ℤ × ℤ) : ℂ :=
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let U := W.map (fun x => x ∘ nativeUVC3LatticeSlots f m hf)
  referencePlanar_sampledValue ((jetF54SamplingKernel G).kernel G.shell 0)
    (U.map (fun x => e ∘ x)) y

/-- The conserving Fourier pairing of the joint sample is the continuum
pairing. Every nonzero reciprocal sector vanishes on the plateau. -/
theorem packet8RouteBSampledCoefficient_hasSum (G : AdaptedInfraredCutoffData)
    (f m : ℕ) (hf : 2 ≤ f) (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure W.variation]
    (hpin : ∀ᵐ x ∂W.variation, x (.inl ⟨0, by omega⟩) = 0)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G 0)
    (hr : InfraredReciprocalMomentum (∑ i, q i)) :
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      packet8RouteBSampledCoefficient G f m hf W y.val *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (if ∑ i, q i = 0 then
        ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q i))
          (x (nativeUVC3LatticeSlots f m hf i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W]
      else 0) := by
  by_cases hz : ∑ i, q i = 0
  · rw [ite_eq_left hz]
    obtain ⟨hs, ht⟩ := packet7C3PlaneCoefficient_fourier G f m hf W hpin q hq hz
    exact ht ▸ hs.hasSum
  · rw [ite_eq_right hz]
    let U := W.map (fun x => x ∘ nativeUVC3LatticeSlots f m hf)
    have : IsFiniteMeasure U.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have hR : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ =>
        x ∘ nativeUVC3LatticeSlots f m hf) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    have hp : ∀ᵐ x ∂U.variation, x 0 = 0 := by
      refine ae_mono VectorMeasure.variation_map_le
        ((ae_map_iff hR.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton 0))).mpr ?_)
      simpa only [Function.comp_apply, nativeUVC3LatticeSlots_zero, Set.mem_singleton_iff]
        using hpin
    have h := p180F54Sample_of_reciprocal G (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G) (f+m-1) q hq hr U hp
    simpa only [ite_eq_right hz, packet8RouteBSampledCoefficient, U] using h

end TiltedIsing.Impl.Reference
