-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePointwiseChoices
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
public import TiltedIsing.Impl.RG.ReferenceLatticeUVFormalReadout
import Mathlib.Tactic

/-! # Carrier-independent selected cumulant readout

A Fourier covariance and arbitrary position probes give an occurrence covariance by
pullback. The selected terms below retain the exact ordered Grassmann signs.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- The bare Fourier cumulant decomposes into retained selections for arbitrary
finite position probes and covariance. -/
theorem referenceLatticeUV_bareFourierCumulant_coord_eq_selections
    {r q m d : ℕ} [Nonempty (Fin (r+q))]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : ReferenceUVBareSlot r q → Fin m → ℂ)
    (E : ReferenceUVBareSlot r q → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E i))
    let K := Matrix.of (fun i j => ∑ s, ∑ t, B i s * C s t * W j t)
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) =
      ∑ s ∈ referenceUV_bareSelections r q u.card,
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant K
          (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) id id E))) := by
  dsimp only
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
    (fun i => (0,E i))
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) = _
  have hcomp : a.insertion (G ∘ F) = fun i => ExteriorAlgebra.map G (a.insertion F i) :=
    funext fun i => (a.insertion_map_linear G F i).symm
  rw [hcomp, referenceUV_covarianceCumulant_linear C B W]
  exact referenceUV_bareCumulant_coord_eq_retainedSelections _ id id E u

/-- The full-label formal logarithm has the same selected occurrence expansion.
The parity assumption is the finite even-insertion condition for the chosen probes. -/
theorem referenceLatticeUV_bareFormalLog_coord_eq_selections
    {r q m d : ℕ} [Nonempty (Fin (r+q))]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : ReferenceUVBareSlot r q → Fin m → ℂ)
    (E : ReferenceUVBareSlot r q → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (hEven : ∀ i, parityMap _
      ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
        (((firstStepGaussianLinearGeneratorMap B W).prodMap
          (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)) ∘
          (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
            (fun i => (0,E i)))) i) = _ ) :
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E i))
    let K := Matrix.of (fun i j => ∑ s, ∑ t, B i s * C s t * W j t)
    (monomialBasis d).coord u
      (((MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
        (referenceUV_formalSourceLog
          (referenceUV_gaussianPartitionSeries C (a.insertion (G ∘ F)) hEven))) :
            Algebra.even d) : Algebra d) =
      ∑ s ∈ referenceUV_bareSelections r q u.card,
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant K
          (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) id id E))) := by
  dsimp only
  rw [referenceLatticeUV_gaussianFormalLog_fullLabel_eq_cumulant]
  exact referenceLatticeUV_bareFourierCumulant_coord_eq_selections C B W E u

end TiltedIsing.Impl.RG
