-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedChoice
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionBranching

/-! # The finite native vacuum logarithm at a connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- The finite occurrence assignments of a canonical vacuum datum. -/
abbrev VacuumPlanarSpatialNativePosition {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (V : Finset Pt) :=
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let q := firstTreeRoleCount role .fastBlack
  Fin (q+q) → JetLeg × V

/-- The signed scalar on one complete native occurrence assignment.
The connected factor is kept outside the complete degree sum. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeSectionTerm
    {r : ℕ} {p : Fin 2 → ℝ × ℝ}
    (d : SourceRGVacuumColorDatum r) (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (z₀ : VacuumPlanarSpatialNativePosition d V) (U : Raw) : ℂ :=
  let z : BulkVacuumOccurrences d := fun i => ((z₀ i).1, (z₀ i).2.val)
  let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  jetKernelOneStepDatumNormalization d.family *
    (jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (fun _ => U)) occ *
      gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
        (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _))

/-- A native logarithm coefficient before taking source derivatives.
All complete positive input degrees are bounded by the finite polynomial's
degree cutoff. The colour and occurrence sums have the canonical signs. -/
theorem vacuumPlanarSpatial_nativeOrder_eq_boundedDatums
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) (r : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun a b =>
      g.value ((ix a).1,(ix a).2.val) ((ix b).1,(ix b).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix U)) (r+1)) =
      ((r+1).factorial : ℂ)⁻¹ * ∑ F : Fin (r+1) → Fin cut,
        let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
        let hf := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).property.1
        ∑ k : VacuumPlanarSpatialVacuumColors (fun i => f i+2),
          let d := vacuumPlanarSpatial_nativeColorDatum f hf k
          ∑ z₀ : VacuumPlanarSpatialNativePosition d V,
            vacuumPlanarSpatial_nativeSectionTerm d g V z₀ U := by
  classical
  intro C E
  rw [← vacuumPlanarSpatial_correctionOrder_eq_logCoefficient g V (2*cut) ix U r]
  let T := vacuumPlanarSpatial_correctionTupleEquiv (r := r) V cut
  unfold finiteVolumeBBFOrderPolynomial
  rw [← Finset.smul_sum, ← T.symm.sum_comp, Fintype.sum_sigma, map_smul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
  let hf := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).property.1
  have h := vacuumPlanarSpatial_nativeCompleteDegree_eq_occurrences g V ix f hf (fun _ => U)
    (vacuumPlanarSpatial_jetGenerator ix)
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  rfl

end TiltedIsing.Impl.RG.Packet3

