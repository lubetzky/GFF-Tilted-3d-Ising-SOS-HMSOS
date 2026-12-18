-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPatchMixture
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowCoupling

/-! # Finite reference window convergence for SOS cutoff mixtures -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- The finite tiling field of the actual complete diagonal law. -/
def sosHistoryReferenceWindowLaw {n a b : ℕ+} (β : ℝ) (hβ : 0 < β)
    (E : Finset (HexVertex × HexVertex)) : Measure (E → Bool) :=
  (sosPhysicalDiagonalLaw (n := n) (Θ₁ := a) (Θ₂ := b) β hβ (fun _ => PUnit.unit) :
    Measure (PhysicalPalmDiagonalData PUnit.{1})).map (E.restrict ∘ Prod.fst)

instance {n a b : ℕ+} (β : ℝ) (hβ : 0 < β)
    (E : Finset (HexVertex × HexVertex)) :
    IsProbabilityMeasure (sosHistoryReferenceWindowLaw (n := n) (a := a) (b := b) β hβ E) :=
  (Measure.isProbabilityMeasure_map_iff
    (((Finset.measurable_restrict E).comp measurable_fst).aemeasurable)).mpr inferInstance

/-- The same window of the SOS source tiling limit. -/
def sosHistoryReferenceWindowLimit (L : StationaryErgodicLozengeLaw)
    (E : Finset (HexVertex × HexVertex)) : Measure (E → Bool) :=
  ((hmsosLozengeProbabilityLaw L).map hmsosDiagonalMatchingObservation :
    Measure (PhysicalPalmDiagonalData PUnit.{1})).map (E.restrict ∘ Prod.fst)

instance (L : StationaryErgodicLozengeLaw) (E : Finset (HexVertex × HexVertex)) :
    IsProbabilityMeasure (sosHistoryReferenceWindowLimit L E) :=
  (Measure.isProbabilityMeasure_map_iff
    (((Finset.measurable_restrict E).comp measurable_fst).aemeasurable)).mpr inferInstance

/-- The SOS reference-limit clause controls the finite reference masses
needed to average the radius kernels, along every admissible winding. -/
theorem sosHistoryReferenceWindow_tendsto {β θ₁ θ₂ : ℝ} (hβ : 0 < β)
    (L : StationaryErgodicLozengeLaw) (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (E : Finset (HexVertex × HexVertex)) :
    Tendsto (fun k => ∑ x, |(sosHistoryReferenceWindowLaw (n := n k) (a := a k)
      (b := b k) β hβ E).real {x} - (sosHistoryReferenceWindowLimit L E).real {x}|)
      atTop (𝓝 0) := by
  let f : PhysicalPalmDiagonalData PUnit.{1} → (E → Bool) := E.restrict ∘ Prod.fst
  have hf : Continuous f := continuous_pi fun x => (continuous_apply x.val).comp continuous_fst
  have ht := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp (hL hβ n a b hw)
  have hpoint (x : E → Bool) :
      Tendsto (fun k => |(sosHistoryReferenceWindowLaw (n := n k) (a := a k)
        (b := b k) β hβ E).real {x} - (sosHistoryReferenceWindowLimit L E).real {x}|)
        atTop (𝓝 0) := by
    have h := ENNReal.tendsto_coe.mpr
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto ht (isClopen_discrete {x}))
    simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ProbabilityMeasure.toMeasure_map,
      Function.comp_apply] at h
    have hr := (ENNReal.continuousAt_toReal (measure_ne_top (sosHistoryReferenceWindowLimit L E) {x})).tendsto.comp h
    change Tendsto (fun k => (sosHistoryReferenceWindowLaw (n := n k) (a := a k)
      (b := b k) β hβ E).real {x}) atTop (𝓝 ((sosHistoryReferenceWindowLimit L E).real {x})) at hr
    simpa only [sub_self, abs_zero] using
      (hr.sub (tendsto_const_nhds (x := (sosHistoryReferenceWindowLimit L E).real {x}))).abs
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun x _ => hpoint x)

/-- The original image expectation of a finite tiling readout is its
integral against the corresponding finite reference window law. -/
theorem sosHistoryReferenceWindow_expectation {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (hβpos : 0 < β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (E : Finset (HexVertex × HexVertex)) (f : (E → Bool) → ℝ) :
    sosImageExpectation β (fun M : RootingVolumeTorusTiling n a b =>
      f (E.restrict (hmsosPhysicalReferenceEdgeField M))) =
      ∑ x, (sosHistoryReferenceWindowLaw (n := n) (a := a) (b := b) β hβpos E).real {x} * f x := by
  classical
  let : Fintype (RootingVolumeTorusTiling n a b) := Fintype.ofFinite _
  let R (M : RootingVolumeTorusTiling n a b) := E.restrict (hmsosPhysicalReferenceEdgeField M)
  let w (M : RootingVolumeTorusTiling n a b) :=
    physicalSosMatchingPartition β M /
      ∑' N : RootingVolumeTorusTiling n a b, physicalSosMatchingPartition β N
  have hi (g : RootingVolumeTorusTiling n a b → ℝ) :
      sosImageExpectation β g = ∑ M, w M * g M := by
    simp only [sosImageExpectation, tsum_fintype, w, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmass (x : E → Bool) :
      (sosHistoryReferenceWindowLaw (n := n) (a := a) (b := b) β hβpos E).real {x} =
        sosImageExpectation β (fun M => if R M = x then 1 else 0) := by
    unfold sosHistoryReferenceWindowLaw
    rw [map_measureReal_apply ((Finset.measurable_restrict _).comp measurable_fst)
      (measurableSet_singleton _)]
    let S : Set (E → Bool) := {x}
    have he : ((E.restrict ∘ Prod.fst) ⁻¹' S : Set (PhysicalPalmDiagonalData PUnit.{1})) =
        (E.restrict ⁻¹' S) ×ˢ Set.univ := by ext p; simp
    rw [he]
    have hf := sosPhysicalDiagonalMeasure_referenceEvent B hβpos hβ
      (fun _ => (PUnit.unit : PUnit.{1})) (E.restrict ⁻¹' S)
      (Finset.measurable_restrict E (show MeasurableSet S from measurableSet_singleton x))
    change (sosPhysicalDiagonalMeasure β
      (fun _ : PhysicalSosDiagonalOrbit n a b => (PUnit.unit : PUnit.{1}))).real _ = _
    change (sosPhysicalDiagonalMeasure β
      (fun _ : PhysicalSosDiagonalOrbit n a b => (PUnit.unit : PUnit.{1}))).real _ = _ at hf
    simpa only [R, S, Set.mem_preimage, Set.mem_singleton_iff] using hf
  simp_rw [hmass, hi, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

end
end TiltedIsing.Impl.Transfer
end
