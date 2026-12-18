-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAmbientSelectedLogs
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Finite logarithm readouts with the transported upper cutoff -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The full-label coefficient of the formal action with integrated
spatial insertions is the integral of the positionwise cumulant.
The hypothesis on parity concerns those integrated bare vertices. -/
private theorem formalLog_eq_spatialCumulantIntegral
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {S : V → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, S i → Algebra n)
    (hB : ∀ i, Integrable (B i) (μ i))
    (heven : ∀ i, GrassmannEven (∫ x, B i x ∂μ i)) :
    let X := fun i => ∫ x, B i x ∂μ i
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_exponentialPartition
        (nativeUVIntegration C P) (fun i => ⟨X i, heven i⟩))) :
      Algebra.even d) : Algebra d) =
      ∫ x, gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution P (B i (x i))) ∂Measure.pi μ := by
  dsimp only
  let X := fun i => (⟨∫ x, B i x ∂μ i, heven i⟩ : Algebra.even _)
  have hc₀ := nativeUVExponentialPartition_constantCoeff C P X
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ hc₀ _ (Fintype.card V)]
  swap
  · rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]
  rw [nativeUVExponentialPartition_eq_gaussian, referenceUV_gaussianPartitionSeries_log_coeff]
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
theorem nativeUVC3TopFormalLog_coord_eq_selectedIntegrals
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (M ambient : ℕ) (h : ℤ) (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL ambient v χ φ
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let X := fun i => (⟨∫ z, B i z ∂μ i, (H i).2⟩ : Algebra.even _)
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL t h M ambient) P) X)
    let E := fun z i => P (referenceUV_bareFourierField L hL ambient χ z i)
    (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) W : Algebra.even d) =
      ∫ x, (referenceUV_barePotentialDensity L v x *
        ∏ i, φ i (x (referenceUV_bareSource i))) *
        ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
          nativeUVC3TopBareSelectedLogDensity L hL v χ t M h u E s j x
        ∂Measure.pi (fun _ : Fin (2*r+q) => m) := by
  intro m μ B H X W E
  let F := fun i z => referenceUV_externalSubstitution P (B i z)
  let C := -nativeUVC3TopBandCovarianceOn L hL t h M ambient
  let G := referenceUV_barePositionByFinVertex (r := r) (q := q)
  let D := fun (z : ∀ i, ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) =>
    gaussianCovarianceJointCumulant C (fun i => F i (z i))
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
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
  let p : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →L[ℂ]
      GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hF (i : Fin (r+q)) : Integrable (F i) (μ i) := p.integrable_comp (H i).1
  have hD : Integrable D (Measure.pi μ) :=
    (referenceUV_gaussianCumulant_integrable_integral_pi μ C F hF).1
  have hG : MeasurePreserving G (Measure.pi fun _ : Fin (2*r+q) => m) (Measure.pi μ) :=
    referenceUV_barePositionByFinVertex_measurePreserving m
  have hlog : ((coeff (referenceUV_labelIndex Finset.univ) W : Algebra.even d) : Algebra d) =
      ∫ z, D z ∂Measure.pi μ :=
    formalLog_eq_spatialCumulantIntegral C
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
    (A.insertion (referenceUV_bareFourierField L hL ambient χ x) i)
  let a := fun i => referenceUV_bareSpatialVertexWeight L v φ (e.symm i) (G x i)
  have hlocal (i : Fin (r+q)) : F i (G x i) = a i • Z i := by
    have hw := bareSpatialDensityWord_eq_slotInsertion L hL ambient χ x (e.symm i)
    change referenceUV_bareSpatialDensityWord L hL ambient χ (e.symm i) (G x i) = _ at hw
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
  have hs := nativeUVC3TopBareFourierCumulantOn_coord_eq_selectedLogs L hL v χ t M ambient h hh hambient u E j x
  dsimp only [E] at hs
  rw [referenceUV_bareFourier_slot_substitution L hL ambient χ x P] at hs
  let V := referenceUV_bareFourierField L hL ambient χ x
  have hInputs : A.insertion (fun i => (V i, P (V i))) = Z :=
    funext fun i => referenceUV_bareFourier_insertion_map L hL ambient χ x P i
  change (monomialBasis d).coord u
    (gaussianCovarianceJointCumulant C (A.insertion (fun i => (V i, P (V i))))) = _ at hs
  rw [hInputs] at hs
  have hselected : read (gaussianCovarianceJointCumulant C Z) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ t M h u E s j x := hs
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

/-- On the common carrier, the direct lower-band coefficient equals
the finite sum of connected upper-block contractions. The degree cap
can be supplied independently of the Fourier carrier. -/
theorem nativeUVC3TopFormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h k : ℤ) (M ambient : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient))) (D : ℕ) :
    let C := -nativeUVC3BandCovariance L hL h k ambient
    let Vtop a := -nativeUVC3TopBandCovarianceOn L hL t a M ambient
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (Vtop k) LinearMap.id) X)
    let A := fun (i : ReferenceUVIncomingBlock V D) =>
      referenceUV_evenExteriorDegree (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
    let b := referenceUV_labelIndex (Finset.univ : Finset V)
    letI : LinearOrder (ReferenceUVIncomingBlock V D) :=
      LinearOrder.lift' (Fintype.equivFin (ReferenceUVIncomingBlock V D))
        (Fintype.equivFin (ReferenceUVIncomingBlock V D)).injective
    (∀ S : Finset V, S.Nonempty → ∀ f, 2 * D < f →
      referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0) →
    ((coeff b (referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (Vtop h) P) X)) :
      Algebra.even d) : Algebra d) =
      ∑ S ∈ (Finset.univ : Finset (ReferenceUVIncomingBlock V D)).powerset with b =
        referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S),
        gaussianCovarianceJointCumulant C
          (fun i : S => referenceUV_externalSubstitution P (A i).val) := by
  classical
  intro C Vtop W A b hD
  let I := ReferenceUVIncomingBlock V D
  let _ : LinearOrder I :=
    LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let E := nativeUVIntegration C P
  let U := referenceUV_labeledIncrement (fun S =>
    ∑ f ∈ Finset.range (2*D+1), referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
  have hU : U = ∑ i : I, monomial (referenceUV_incomingBlockIndex i) (A i) := by
    unfold U referenceUV_labeledIncrement
    calc
      _ = ∑ S ∈ referenceUV_occupiedLabelSets V,
          monomial (referenceUV_labelIndex S)
            (∑ f ∈ Finset.range (2*D+1),
              referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f) :=
        Finset.sum_congr (by ext S; simp [referenceUV_occupiedLabelSets]) fun _ _ => rfl
      _ = _ := by
        rw [Fintype.sum_prod_type, ← Finset.sum_attach (referenceUV_occupiedLabelSets V)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact (Fin.sum_univ_eq_sum_range (fun f =>
          monomial (referenceUV_labelIndex i.val)
            (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex i.val) W) f))
          (2*D+1)).symm
  have hempty : referenceUV_labelIndex (∅ : Finset V) = 0 := by ext i; simp
  have hU₀ : U.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hempty]
    simp [U, referenceUV_labeledIncrement_coeff]
  have hW₀ : W.constantCoeff = 0 := by
    apply PowerSeries.constantCoeff_subst_eq_zero _ _ PowerSeries.constantCoeff_log
    rw [map_sub, map_one, nativeUVExponentialPartition_constantCoeff, sub_self]
  have hE := nativeUVIntegration_one C P
  have hread : coeff b (referenceUV_formalSourceShellStep E.toAddMonoidHom U) =
      coeff b (referenceUV_formalSourceShellStep E.toAddMonoidHom W) := by
    apply referenceUV_formalSourceShellStep_coeff_congr E hE U W hU₀ hW₀
    intro a ha
    rw [← referenceUV_labelIndex_support_of_le a ha]
    by_cases hs : a.support = ∅
    · rw [hs, hempty, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hU₀, hW₀]
    · rw [show coeff (referenceUV_labelIndex a.support) U =
        ∑ i ∈ Finset.range (2*D+1), referenceUV_evenExteriorDegree
          (coeff (referenceUV_labelIndex a.support) W) i by
          simp [U, referenceUV_labeledIncrement_coeff, hs]]
      exact referenceUV_sum_evenExteriorDegree_of_vanishing _ _ (hD _ (Finset.nonempty_iff_ne_empty.mpr hs))
  have hstep : referenceUV_formalSourceShellStep E.toAddMonoidHom W =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (Vtop h) P) X) :=
    nativeUVC3TopFormalLogOn_shellStep L hL t h k M ambient P X
  rw [← hstep, ← hread, hU]
  have hI (i : I) : referenceUV_incomingBlockIndex i ≠ 0 := by
    intro hz
    have hp := i.1.property
    have hne : i.1.val ≠ ∅ := by simpa [referenceUV_occupiedLabelSets] using hp
    apply hne
    simpa [referenceUV_incomingBlockIndex] using congrArg Finsupp.support hz
  have H := referenceUV_formalSourceShellStep_fullLabel_eq_auxiliarySum
    referenceUV_incomingBlockIndex hI A E.toAddMonoidHom hE
  dsimp only at H
  rw [H, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr (by ext S; simp [b]) fun S _ => ?_
  exact shellStep_linear_coeff_eq_cumulant C P A S

end TiltedIsing.Impl.Reference
