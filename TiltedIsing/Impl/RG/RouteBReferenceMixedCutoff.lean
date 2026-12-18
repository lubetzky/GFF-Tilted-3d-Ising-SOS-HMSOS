-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSlotSampling
public import TiltedIsing.Impl.RG.RouteBReferenceMeasure
import TiltedIsing.Impl.Reference.C3SeedNoReciprocalAlias
import Mathlib.Tactic

/-! # A fixed source plateau for the sampled C.3 endpoint -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- Field slots keep the shell-zero sampler. Source slots use the
same fixed radius at every member and for both source orders. -/
@[expose] noncomputable def routeBReferenceSlotRadius
    (G : AdaptedInfraredCutoffData) (f m : ℕ) (hf : 2 ≤ f) (b : ℝ) :
    Fin (f+m-1+1) → ℝ :=
  fun i => (nativeUVC3LatticeSlots f m hf i).elim (fun _ => jetEnlargedSamplingRadius G 0)
    (fun _ => b)

/-- Sample the continuum coefficient with the field filter and a
fixed source filter, using the same pin and physical coordinate map. -/
@[expose] noncomputable def routeBReferenceMixedSample (G : AdaptedInfraredCutoffData)
    (f m : ℕ) (hf : 2 ≤ f) (b : ℝ) (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (y : Fin (f+m-1+1) → ℤ × ℤ) : ℂ :=
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let U := W.map (fun x => x ∘ nativeUVC3LatticeSlots f m hf)
  routeB_slotSample
    (fun i => shellInverseFourierInterpolation
      (jetCircularSamplingCutoff (routeBReferenceSlotRadius G f m hf b i)))
    (U.map (fun x => e ∘ x)) y

/-- The mixed sampler reproduces conserving tests throughout the 
field plateau and the independent source plateau. -/
theorem routeBReferenceUVSample_mixed_hasSum (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (hfin)
    (hp : ∀ r, ∀ᵐ x ∂(V f m hf χ α r).variation, x (.inl ⟨0, by omega⟩) = 0)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius G f m hf b i) :
    let W := routeBReferenceUVMeasure G g V f m hf χ α hfin
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      routeBReferenceMixedSample G f m hf b W y.val *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q i))
          (x (nativeUVC3LatticeSlots f m hf i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W]) := by
  intro W
  obtain ⟨hW, hpin⟩ := routeBReferenceUVMeasure_finite_and_pinned G g V f m hf χ α hfin hp
  let := hW
  let R (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ nativeUVC3LatticeSlots f m hf
  let U := W.map R
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let E (x : Fin (f+m-1+1) → ℝ × ℝ) := e ∘ x
  let ν := U.map E
  have : IsFiniteMeasure U.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  have hE : Measurable E :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hU : ∀ᵐ x ∂U.variation, x 0 = 0 := by
    refine ae_mono VectorMeasure.variation_map_le
      ((ae_map_iff hR.aemeasurable ((measurable_pi_apply 0) (measurableSet_singleton 0))).mpr ?_)
    simpa only [R, Function.comp_apply, nativeUVC3LatticeSlots_zero, Set.mem_singleton_iff]
      using hpin
  let d := routeBReferenceSlotRadius G f m hf b
  have hroot : d 0 = jetEnlargedSamplingRadius G 0 := by
    simp [d, routeBReferenceSlotRadius, nativeUVC3LatticeSlots_zero]
  obtain ⟨hF54, hF54π⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  have hd (i) : 0 < d i := by
    cases h : nativeUVC3LatticeSlots f m hf i <;>
      simp [d, routeBReferenceSlotRadius, h, hF54, hb]
  have hdπ (i) : 2 * d i < Real.pi := by
    cases h : nativeUVC3LatticeSlots f m hf i <;>
      simp [d, routeBReferenceSlotRadius, h, hF54π, hbπ]
  obtain ⟨hF, hread⟩ := routeB_sampling_pinned_fourier G 0 (f+m-1)
    d hd hdπ hroot q (fun i => (hq i.succ).trans (by linarith [hdπ i.succ, hd i.succ]))
    hsum ν (referencePlanar_positionMap_pin e 0 U hU)
  have hcut (i) : jetCircularSamplingCutoff (d i) (q i) = 1 :=
    routeB_circularSampling_cutoff_eq_one _ (hd i) _ (hq i)
  simp only [hcut, Finset.prod_const_one, one_mul] at hread
  let test (x : Fin (f+m-1+1) → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (x i)
  have ht : Continuous test := continuous_finsetProd _ fun i _ =>
    (o4WardSamplingPhase_continuous _).comp (continuous_apply i)
  have hiU : U.Integrable (test ∘ E) := by
    refine Integrable.of_bound (ht.measurable.comp hE).aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    simp [test, norm_prod, o4WardSamplingPhase_norm]
  have hiW : W.Integrable ((test ∘ E) ∘ R) := by
    refine Integrable.of_bound ((ht.measurable.comp hE).comp hR).aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    simp [test, norm_prod, o4WardSamplingPhase_norm]
  have hI : (∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) = _ := calc
    _ = ∫ᵛ x, (test ∘ E) x ∂[ContinuousLinearMap.mul ℝ ℂ; U] :=
      VectorMeasure.integral_map hE ht.measurable.aestronglyMeasurable hiU
    _ = ∫ᵛ x, ((test ∘ E) ∘ R) x ∂[ContinuousLinearMap.mul ℝ ℂ; W] :=
      VectorMeasure.integral_map hR (ht.measurable.comp hE).aestronglyMeasurable hiW
    _ = ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q i))
          (x (nativeUVC3LatticeSlots f m hf i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W] := by
      congr 1
      funext x
      simp only [Function.comp_apply, test, E, R]
      exact Finset.prod_congr rfl fun i _ => nativeUVC3PositionEquiv_symm_phase
        (packet7C3Parameters G) _ (packet7C3PositionScale_pos G) (q i) (R x i)
  rw [hI] at hread
  exact hread ▸ hF.hasSum

end TiltedIsing.Impl.RG.Packet3
