-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
public import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini

/-! # Pull the slow covariance back to the original sites with retained fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

/-- Pulling a slow Gaussian back along the colour-preserving site map
keeps the surviving field substitution in the original order. This is
the exterior-algebra version of the vacuum site pullback and includes
singular fast and slow matrices. -/
theorem physicalTorusLiftedSiteMoment_eq_add_covariance
    {n d m e : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (P : GeneratorSpace m →ₗ[ℂ] GeneratorSpace e)
    (B W : Fin n → Fin m → ℂ) (hF : F.comp E = firstStepGaussianLinearGeneratorMap B W)
    (X : Algebra n) :
    let Ksite := Matrix.of fun i j => ∑ a, ∑ b, B i a * K a b * W j b
    finiteVolumeShellMoment K LinearMap.id P
      (ExteriorAlgebra.map F (finiteVolumeShellMoment C LinearMap.id E X)) =
      finiteVolumeShellMoment (C+Ksite) LinearMap.id (P.comp (F.comp E)) X := by
  intro Ksite
  let L := firstStepGaussianLinearGeneratorMap B W
  have hrestrict :
      ExteriorAlgebra.map F (finiteVolumeShellMoment C LinearMap.id E X) =
        ExteriorAlgebra.map L (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
    have hleft : (LinearMap.id.prodMap F).comp (LinearMap.id.prod E) =
        (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod L := by
      exact LinearMap.ext fun x => Prod.ext rfl (LinearMap.congr_fun hF x)
    have hright : (LinearMap.id.prodMap L).comp (LinearMap.id.prod LinearMap.id) =
        (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod L := rfl
    change ExteriorAlgebra.map F
        (referenceUV_gaussianWithSurvivors C (ExteriorAlgebra.map (LinearMap.id.prod E) X)) =
      ExteriorAlgebra.map L
        (referenceUV_gaussianWithSurvivors C (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) X))
    rw [← referenceUV_gaussianWithSurvivors_map C F, ← referenceUV_gaussianWithSurvivors_map C L]
    simp only [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,hleft,hright]
  rw [hrestrict, hF]
  let Y := finiteVolumeShellMoment C LinearMap.id LinearMap.id X
  have hcomp : (LinearMap.id.prod P).comp L =
      (L.prodMap (LinearMap.id : GeneratorSpace e →ₗ[ℂ] _)).comp
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod (P.comp L)) := rfl
  have hsecond : finiteVolumeShellMoment K LinearMap.id P (ExteriorAlgebra.map L Y) =
      finiteVolumeShellMoment Ksite LinearMap.id (P.comp L) Y := by
    unfold finiteVolumeShellMoment
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    rw [externalCovarianceFunctional_colourLinear_naturality K B W LinearMap.id,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact hsecond.trans (lastMode_selectedMoment_add_covariance C Ksite (P.comp L) X).symm

end TiltedIsing.Impl.RG.Packet3

