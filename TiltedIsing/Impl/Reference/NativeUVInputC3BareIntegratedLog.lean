-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
public import TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Integrated bare-vertex readout of the actual Appendix C.3 log -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem algebraContinuousSMul (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] :
    ContinuousSMul ℂ A :=
  IsBoundedSMul.continuousSMul

private theorem bareSpatialDensityWord_eq_slotInsertion {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (χ : Fin q → Bool)
    (x : ReferenceUVBarePositions r q) (i : Fin r ⊕ Fin q) :
    referenceUV_bareSpatialDensityWord L hL M χ i (referenceUV_barePositionByVertex x i) =
      (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
        (referenceUV_bareFourierField L hL M χ x) (finSumFinEquiv i) := by
  cases i with
  | inl j =>
    simpa [referenceUV_bareSpatialDensityWord, referenceUV_barePositionByVertex] using
      (referenceUV_bareFourier_coupling_insertion L hL M χ x j).symm
  | inr j =>
    simpa [referenceUV_bareSpatialDensityWord, referenceUV_barePositionByVertex] using
      (referenceUV_bareFourier_source_insertion L hL M χ x j).symm

/-- The full-label coefficient of the formal action with integrated
spatial insertions is the integral of the positionwise cumulant.
The hypothesis on parity concerns those integrated bare vertices. -/
theorem nativeUVC3FormalLog_eq_spatialCumulantIntegral
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    {S : V → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, S i → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hB : ∀ i, Integrable (B i) (μ i))
    (heven : ∀ i, GrassmannEven (∫ x, B i x ∂μ i)) :
    let X := fun i => ∫ x, B i x ∂μ i
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_exponentialPartition
        (nativeUVIntegration (-nativeUVC3BandCovariance L hL h N M) P) (fun i => ⟨X i, heven i⟩))) :
      Algebra.even d) : Algebra d) =
      ∫ x, gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h N M)
        (fun i => referenceUV_externalSubstitution P (B i (x i))) ∂Measure.pi μ := by
  dsimp only
  let X := fun i => (⟨∫ x, B i x ∂μ i, heven i⟩ : Algebra.even _)
  let C := -nativeUVC3BandCovariance L hL h N M
  have hc₀ := nativeUVExponentialPartition_constantCoeff C P X
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hc₀ _ (Fintype.card V)]
  swap
  · rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]
  rw [nativeUVExponentialPartition_eq_gaussian, referenceUV_gaussianPartitionSeries_log_coeff]
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI codomainAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI codomainSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n d) := algebraContinuousSMul _
  let P' : Algebra n →L[ℂ] GaussianExternalAlgebra n d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hBi (i : V) : Integrable (fun x => referenceUV_externalSubstitution P (B i x)) (μ i) :=
    P'.integrable_comp (hB i)
  rw [referenceUV_gaussianCumulant_integral_pi μ _
    (fun i x => referenceUV_externalSubstitution P (B i x)) hBi]
  congr 1
  funext i
  exact (P'.integral_comp_comm (hB i)).symm

/-- The polarized bare log at the specified C.3 band is the integral of
the selected logarithmic position densities with the prescribed
potential and source factors. The surviving field test is the same
linear map in the Fourier action and in each selected log. -/
theorem nativeUVC3FormalLog_coord_eq_selectedIntegrals
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let X := fun i => (⟨∫ z, B i z ∂μ i, (H i).2⟩ : Algebra.even _)
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3BandCovariance L hL h M M) P) X)
    let E := fun z i => P (referenceUV_bareFourierField L hL M χ z i)
    (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) W : Algebra.even d) =
      ∫ x, (referenceUV_barePotentialDensity L v x *
        ∏ i, φ i (x (referenceUV_bareSource i))) *
        ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
          nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x
        ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
  intro m μ B H X W E
  let F := fun i z => referenceUV_externalSubstitution P (B i z)
  let C := -nativeUVC3BandCovariance L hL h M M
  let G := referenceUV_barePositionByFinVertex (r := r) (q := q)
  let D := fun (z : ∀ i, ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) =>
    gaussianCovarianceJointCumulant C (fun i => F i (z i))
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  letI incomingAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI externalAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI incomingSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI externalSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n d) := algebraContinuousSMul _
  let read : Algebra d →L[ℂ] ℂ := ((monomialBasis d).coord u).toContinuousLinearMap
  let p : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →L[ℂ]
      GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hF (i : Fin (r+q)) : Integrable (F i) (μ i) := p.integrable_comp (H i).1
  have hD : Integrable D (Measure.pi μ) :=
    (referenceUV_gaussianCumulant_integrable_integral_pi μ C F hF).1
  have hG : MeasurePreserving G (Measure.pi fun _ : Fin (2*r+q) => m) (Measure.pi μ) :=
    referenceUV_barePositionByFinVertex_measurePreserving m
  have hlog : ((coeff (referenceUV_labelIndex Finset.univ) W : Algebra.even d) : Algebra d) =
      ∫ z, D z ∂Measure.pi μ :=
    nativeUVC3FormalLog_eq_spatialCumulantIntegral L hL h M M
      P μ B (fun i => (H i).1) (fun i => (H i).2)
  change read (coeff (referenceUV_labelIndex Finset.univ) W : Algebra.even d) = _
  rw [hlog]
  refine (read.integral_comp_comm hD).symm.trans ?_
  have hmap : (∫ z, read (D z) ∂Measure.pi μ) =
      ∫ x, read (D (G x)) ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
    rw [← hG.map_eq]
    exact integral_map hG.measurable.aemeasurable
      (hG.map_eq.symm ▸ (read.integrable_comp hD).aestronglyMeasurable)
  refine hmap.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let A := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let Z := fun i => referenceUV_externalSubstitution P
    (A.insertion (referenceUV_bareFourierField L hL M χ x) i)
  let a := fun i => referenceUV_bareSpatialVertexWeight L v φ (e.symm i) (G x i)
  have hlocal (i : Fin (r+q)) : F i (G x i) = a i • Z i := by
    have hw := bareSpatialDensityWord_eq_slotInsertion L hL M χ x (e.symm i)
    change referenceUV_bareSpatialDensityWord L hL M χ (e.symm i) (G x i) = _ at hw
    have hm : finSumFinEquiv (e.symm i) = i := e.apply_symm_apply _
    rw [hm] at hw
    change referenceUV_externalSubstitution P (a i • _) = _
    rw [hw, map_smul]
  have ha : (∏ i, a i) = referenceUV_barePotentialDensity L v x *
      ∏ i, φ i (x (referenceUV_bareSource i)) := by
    rw [← Equiv.prod_comp e a, Fintype.prod_sum_type]
    unfold referenceUV_barePotentialDensity
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      change referenceUV_bareSpatialVertexWeight L v φ (e.symm (e (.inl j)))
        (referenceUV_barePositionByVertex x (e.symm (e (.inl j)))) = _
      rw [e.symm_apply_apply]
      simp [referenceUV_bareSpatialVertexWeight, referenceUV_barePositionByVertex]
    · apply Finset.prod_congr rfl
      intro j _
      change referenceUV_bareSpatialVertexWeight L v φ (e.symm (e (.inr j)))
        (referenceUV_barePositionByVertex x (e.symm (e (.inr j)))) = _
      rw [e.symm_apply_apply]
      simp [referenceUV_bareSpatialVertexWeight, referenceUV_barePositionByVertex]
  have hs := nativeUVC3BareFourierCumulant_coord_eq_selectedLogs L hL v χ M h u E j x
  dsimp only [E] at hs
  rw [referenceUV_bareFourier_slot_substitution L hL M χ x P] at hs
  let V := referenceUV_bareFourierField L hL M χ x
  have hInputs : A.insertion (fun i => (V i, P (V i))) = Z :=
    funext fun i => referenceUV_bareFourier_insertion_map L hL M χ x P i
  change (monomialBasis d).coord u
    (gaussianCovarianceJointCumulant C (A.insertion (fun i => (V i, P (V i))))) = _ at hs
  rw [hInputs] at hs
  have hselected : read (gaussianCovarianceJointCumulant C Z) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x := hs
  change read (gaussianCovarianceJointCumulant C (fun i => F i (G x i))) = _ * _
  rw [← hselected]
  have hmul :
      gaussianCovarianceJointCumulant C (fun i => a i • Z i) =
        (∏ i, a i) • gaussianCovarianceJointCumulant C Z := by
    rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian]
    exact (firstSourceCumulantMultilinear (externalCovarianceFunctional C)).map_smul_univ a Z
  calc
    _ = read ((∏ i, a i) • gaussianCovarianceJointCumulant C Z) :=
      congrArg read ((congrArg (gaussianCovarianceJointCumulant C) (funext hlocal)).trans hmul)
    _ = _ := by
      rw [← ha]
      exact read.map_smul (∏ i, a i) (gaussianCovarianceJointCumulant C Z)

end TiltedIsing.Impl.Reference
