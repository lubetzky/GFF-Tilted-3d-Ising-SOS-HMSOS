-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSitePullback

/-! # Absorb the planar correction before the regular shells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- In the finite spatial section the UV correction absorbs the bilinear
compensator into the original site covariance and outgoing waves. -/
theorem vacuumPlanarSpatial_correctionFieldMoment_eq_pulledBack
    {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (X : Algebra n)
    (hA : (1 + J.transpose * C).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let A := 1 + J.transpose * C
    let B := 1 + C * J.transpose
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let Q := J - J * K.transpose * J
    let site := fast + Matrix.of (fun u v => ∑ i, ∑ j, b u i * K i j * w v j)
    finiteVolumeShellMoment C LinearMap.id emit
      (finiteVolumeShellMoment fast LinearMap.id L X * bilinearExp m J) =
      A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
        finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp L) X) := by
  intro L A B K R Q site
  let X₀ := finiteVolumeShellMoment fast LinearMap.id L X
  have hmap := field_shellMoment_map_surviving C LinearMap.id emit (X₀ * bilinearExp m J)
  rw [LinearMap.comp_id] at hmap
  rw [hmap]
  change ExteriorAlgebra.map emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id (X₀ * bilinearExp m J)) = _
  rw [vacuumPlanarSpatial_absorbField_of_denominator C J X₀ hA,map_smul,map_mul]
  change A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
    ExteriorAlgebra.map emit (finiteVolumeShellMoment K LinearMap.id R X₀)) = _
  rw [← field_shellMoment_map_surviving]
  have hp := physicalTorusLiftedSiteMoment_eq_add_covariance fast K L
    LinearMap.id (emit.comp R) b w (LinearMap.id_comp L) X
  simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply, LinearMap.id_comp] using
    congrArg (fun Y => A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) * Y)) hp

end TiltedIsing.Impl.RG.Packet3
