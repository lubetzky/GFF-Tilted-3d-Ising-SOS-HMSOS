-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLabelledLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedAmbient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Tactic

/-! # Projecting the actual outer activity to the finite spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- Projecting the output before taking a connected order gives the same
coefficient as projecting the already computed finite connected order. -/
theorem vacuumPlanarSpatial_outerLogCoeff_map
    {n d m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (X : Algebra n) (r : ℕ) :
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod lift)).toLinearMap
    let E' := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp lift))).toLinearMap
    ExteriorAlgebra.map P (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) r) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E' X) r := by
  intro E E'
  have hm (Y : Algebra n) : (ExteriorAlgebra.map P) (E Y) = E' Y := by
    have h : LinearMap.id.prod (P.comp lift) = (LinearMap.id.prodMap P).comp (LinearMap.id.prod lift) := by
      ext x <;> rfl
    change ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id lift Y) =
      finiteVolumeShellMoment C LinearMap.id (P.comp lift) Y
    unfold finiteVolumeShellMoment
    rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
      externalCovarianceFunctional_map_prodMap C P]
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  apply congrArg (fun F => firstSourceOrdinaryLogCoefficient F r)
  apply PowerSeries.ext
  intro j
  simp only [PowerSeries.coeff_mk, firstSourceExternalMomentSeries, hm]

private theorem vacuumPlanarSpatial_initialBasis_empty
    {X : Type*} [LinearOrder X] : (initialEndpoint_exteriorBasis (X := X)) ∅ = 1 := by
  unfold initialEndpoint_exteriorBasis
  rw [ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty (α := X)),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]

private theorem vacuumPlanarSpatial_initialBasis_augmentation
    {X : Type*} [LinearOrder X] (Y : ExteriorAlgebra ℂ (X →₀ ℂ)) :
    (initialEndpoint_exteriorBasis (X := X)).coord ∅ Y = ExteriorAlgebra.algebraMapInv Y := by
  classical
  let b := initialEndpoint_exteriorBasis (X := X)
  let ε : ExteriorAlgebra ℂ (X →₀ ℂ) →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have h : b.coord ∅ = ε.toLinearMap := by
    apply b.ext
    intro S
    by_cases he : S = ∅
    · subst S
      calc
        b.coord ∅ (b ∅) = 1 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
        _ = ε.toLinearMap (b ∅) := by
          rw [show b ∅ = 1 from vacuumPlanarSpatial_initialBasis_empty, AlgHom.toLinearMap_apply, map_one]
    · have hz : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have hε : ε (b S) = 0 := by
        unfold b initialEndpoint_exteriorBasis
        rw [ExteriorAlgebra.basis_apply]
        change ε (ExteriorAlgebra.ιMulti ℂ S.card _) = 0
        rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
        simp only [List.map_ofFn, Function.comp_def, ε, ExteriorAlgebra.algebraMapInv,
          ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate, zero_pow hz]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm he),
        AlgHom.toLinearMap_apply, hε]
  exact DFunLike.congr_fun h Y

/-- Removing the ambient scalar and then applying the ordered jet
substitution removes exactly the scalar of the finite projected log. -/
theorem vacuumPlanarSpatial_outerPositive_eq_projectedPositive
    [LinearOrder FieldOccurrence] {d m : ℕ} (sites : ℕ ≃ HexCoord)
    (P : (FieldOccurrence →₀ ℂ) →ₗ[ℂ] GeneratorSpace m) (Y : Algebra d) :
    let B := initialEndpoint_windowGeneratorMap sites d
    let Z := ExteriorAlgebra.map B Y
    let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
    ExteriorAlgebra.map P (Z - b.coord ∅ Z • b ∅) =
      vacuumPlanarSpatial_positivePart m (ExteriorAlgebra.map (P.comp B) Y) := by
  intro B Z b
  have hε : ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map (P.comp B)) =
      ExteriorAlgebra.algebraMapInv := by
    ext v
    simp [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.map_apply_ι]
  have hε' : ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map B) =
      ExteriorAlgebra.algebraMapInv := by
    ext v
    simp [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.map_apply_ι]
  rw [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    map_sub, map_smul, vacuumPlanarSpatial_initialBasis_empty, map_one,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  apply congrArg₂ (· - ·) rfl
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  apply congrArg (fun a : ℂ => a • (1 : Algebra m))
  rw [vacuumPlanarSpatial_initialBasis_augmentation, grassmannScalarPart_eq_augmentation]
  have hA := DFunLike.congr_fun hε Y
  have hB := DFunLike.congr_fun hε' Y
  rw [AlgHom.comp_apply, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply] at hA
  exact hB.trans hA.symm

end TiltedIsing.Impl.RG.Packet3

