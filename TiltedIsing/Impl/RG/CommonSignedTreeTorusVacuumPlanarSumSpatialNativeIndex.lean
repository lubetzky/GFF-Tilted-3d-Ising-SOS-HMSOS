-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeOrder

/-! # The bounded native degrees and spatial occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- The complete native degrees at one finite exterior cutoff. -/
@[expose] def vacuumPlanarSpatial_nativeDegree {r cut : ℕ} (F : Fin (r+1) → Fin cut) :
    Fin (r+1) → ℕ := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val

/-- The native datum from one complete bounded degree tuple and colour. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeBoundedDatum {r cut : ℕ}
    (F : Fin (r+1) → Fin cut)
    (k : VacuumPlanarSpatialVacuumColors (fun i => vacuumPlanarSpatial_nativeDegree F i+2)) :
    SourceRGVacuumColorDatum (r+1) :=
  vacuumPlanarSpatial_nativeColorDatum (vacuumPlanarSpatial_nativeDegree F)
    (fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).property.1) k

/-- All finite native degree, colour and position choices at fixed order. -/
abbrev VacuumPlanarSpatialNativeIndex (V : Finset Pt) (r cut : ℕ) :=
  Σ F : Fin (r+1) → Fin cut,
    Σ k : VacuumPlanarSpatialVacuumColors (fun i => vacuumPlanarSpatial_nativeDegree F i+2),
      VacuumPlanarSpatialNativePosition (vacuumPlanarSpatial_nativeBoundedDatum F k) V

private theorem vacuumPlanarSpatial_nativeIndex_sum (V : Finset Pt) (r cut : ℕ)
    (f : VacuumPlanarSpatialNativeIndex V r cut → ℂ) :
    (∑ i, f i) = ∑ F : Fin (r+1) → Fin cut,
      ∑ k : VacuumPlanarSpatialVacuumColors (fun i => vacuumPlanarSpatial_nativeDegree F i+2),
        ∑ z : VacuumPlanarSpatialNativePosition (vacuumPlanarSpatial_nativeBoundedDatum F k) V,
          f ⟨F,k,z⟩ := by
  unfold VacuumPlanarSpatialNativeIndex at f
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]

/-- The actual scalar native coefficient as a sum over the finite index. -/
theorem vacuumPlanarSpatial_nativeOrder_eq_index
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) (r : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun a b =>
      g.value ((ix a).1,(ix a).2.val) ((ix b).1,(ix b).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix U)) (r+1)) =
      ((r+1).factorial : ℂ)⁻¹ * ∑ i : VacuumPlanarSpatialNativeIndex V r cut,
        vacuumPlanarSpatial_nativeSectionTerm (vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1) g V i.2.2 U := by
  intro C E
  refine (vacuumPlanarSpatial_nativeOrder_eq_boundedDatums g V cut ix U r).trans ?_
  exact congrArg (fun a : ℂ => ((r+1).factorial : ℂ)⁻¹ * a)
    (vacuumPlanarSpatial_nativeIndex_sum V r cut (fun i =>
      vacuumPlanarSpatial_nativeSectionTerm (vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1)
        g V i.2.2 U)).symm

end TiltedIsing.Impl.RG.Packet3

