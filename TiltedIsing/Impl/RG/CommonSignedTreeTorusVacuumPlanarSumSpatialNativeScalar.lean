-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments

/-! # The scalar native functional and its actual activity coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The augmented shell coefficients are the connected coefficients of the
actual scalar native functional. The exterior augmentation is applied
at each power of the same finite Grassmann input. -/
theorem vacuumPlanarSpatial_nativeLogCoeff_eq_scalarFunctional
    {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (X : Algebra m) (n : ℕ) :
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    grassmannScalarPart m (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) n) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) n := by
  intro E
  let aug : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  rw [grassmannScalarPart_eq_augmentation]
  change aug (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) n) = _
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  apply congrArg (fun F => firstSourceOrdinaryLogCoefficient F n)
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_mk, firstSourceExternalMomentSeries]
  apply congrArg (fun z : ℂ => (k.factorial : ℂ)⁻¹ • z)
  have h (Y : Algebra m) : aug (E Y) = gaussianCovarianceFunctional C Y := by
    rw [← AlgHom.toLinearMap_apply, ← grassmannScalarPart_eq_augmentation]
    change grassmannScalarPart m (finiteVolumeShellMoment C LinearMap.id LinearMap.id Y) = _
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact h (X^k)

end TiltedIsing.Impl.RG.Packet3

