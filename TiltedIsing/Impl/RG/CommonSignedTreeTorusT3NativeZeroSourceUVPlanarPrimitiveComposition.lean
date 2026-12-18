-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitivePullback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveCentering
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # The finite positive planar composition at a single primitive activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The positive connected orders of the absorbed original-site moment
are those of the normalized correction moment of the exponentiated positive
outer orders. The compensator is fixed at primitive order zero. The
normalizing unit is the full correction output at zero activity, including
its surviving quadratic exponential. -/
theorem physicalT3_nativeUVPlanarPrimitiveComposition_of_denominator
    {n m d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C H J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (X : Algebra n)
    (hA : (1 + J.transpose * (C+H)).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let A := 1 + J.transpose * (C+H)
    let B := 1 + (C+H) * J.transpose
    let K := (C+H) * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let site := fast + Matrix.of (fun u v => ∑ i, ∑ j, b u i * K i j * w v j)
    let M := PowerSeries.mk (fun k => ((k.factorial : ℂ)⁻¹) •
      finiteVolumeShellMoment fast LinearMap.id L (X^k))
    let stage (Y : Algebra m) := finiteVolumeShellMoment H LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id (Y * bilinearExp m J))
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod ((emit.comp R).comp L))).toLinearMap
    let P := PowerSeries.mk (fun k =>
      vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient M k))
    ∃ u : (Algebra d)ˣ, (u : Algebra d) = stage 1 ∧
      ∀ k,
        vacuumPlanarSpatial_positivePart d
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k) =
        vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
          (PowerSeries.mk (fun j => (↑u⁻¹ : Algebra d) *
            stage (PowerSeries.coeff j (vacuumPlanarSpatial_activityExp P)))) k) := by
  intro L A B K R site M stage absorbed P
  let S : Algebra m →ₗ[ℂ] Algebra d :=
    (((externalCovarianceFunctional H).comp
      (ExteriorAlgebra.map (LinearMap.id.prod emit)).toLinearMap).comp
      ((externalCovarianceFunctional C).comp
        (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap)).comp
      (LinearMap.mulRight ℂ (bilinearExp m J))
  have hStage (Y : Algebra m) : S Y = stage Y := rfl
  let U := PowerSeries.mk (fun j => S (PowerSeries.coeff j M))
  have hM : PowerSeries.coeff 0 M = 1 := by
    simp only [M, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, pow_zero]
    unfold finiteVolumeShellMoment
    rw [map_one]
    simpa only [map_one, one_mul, Reference.TwoBlock.gaussianCovarianceFunctional_one', one_smul] using
      externalCovarianceFunctional_separated fast (1 : Algebra n) (1 : Algebra m)
  have hU : PowerSeries.constantCoeff U = stage 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hM, hStage]
  obtain ⟨hUnit, hAtZero, hPull, _⟩ :=
    physicalT3_nativeUVPlanarPrimitivePullback_of_denominator fast C H J b w emit X hA
  change IsUnit (A.det • ExteriorAlgebra.map emit (bilinearExp m (J - J * K.transpose * J))) at hUnit
  have hUnabsorbed : (PowerSeries.mk fun j => ((j.factorial : ℂ)⁻¹) • stage
      (finiteVolumeShellMoment fast LinearMap.id L (X^j))) = U := by
    ext j
    simp only [U, M, PowerSeries.coeff_mk, map_smul, ← hStage]
  rw [hUnabsorbed, hU] at hAtZero
  rw [hUnabsorbed, ← hAtZero] at hPull
  change U = PowerSeries.C (stage 1) * firstSourceExternalMomentSeries absorbed X at hPull
  obtain ⟨u, hu⟩ := hAtZero ▸ hUnit
  let E := (LinearMap.mulLeft ℂ (↑u⁻¹ : Algebra d)).comp S
  have hE : E 1 = 1 := by
    change (↑u⁻¹ : Algebra d) * S 1 = 1
    rw [hStage, ← hu, Units.inv_mul]
  have hOriginal : PowerSeries.mk (fun j => E (PowerSeries.coeff j M)) =
      firstSourceExternalMomentSeries absorbed X := by
    ext j
    rw [PowerSeries.coeff_mk]
    simp only [E, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← show PowerSeries.coeff j U = S (PowerSeries.coeff j M) from PowerSeries.coeff_mk _ _]
    rw [hPull, PowerSeries.coeff_C_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  let ε₀ : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let ε₁ : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hPositive (q : ℕ) (F : PowerSeries (Algebra q)) :
      PowerSeries.mk (fun j =>
        vacuumPlanarSpatial_positivePart q (firstSourceOrdinaryLogCoefficient F j)) =
      firstSourceOrdinaryLogSeries F -
        PowerSeries.map ((Algebra.ofId ℂ (Algebra q)).comp
          (ExteriorAlgebra.algebraMapInv : Algebra q →ₐ[ℂ] ℂ)).toRingHom
          (firstSourceOrdinaryLogSeries F) := by
    ext j
    simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_map,
      firstSourceOrdinaryLogSeries, vacuumPlanarSpatial_positivePart, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, grassmannScalarPart_eq_augmentation,
      AlgHom.toLinearMap_apply, Algebra.linearMap_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.comp_apply, Algebra.ofId_apply]
  have h := physicalT3_nativeUVPlanarCenteredLog_transport ε₀ ε₁ E hE M hM
  dsimp only at h
  rw [← hPositive m M, hOriginal, ← hPositive d, ← hPositive d] at h
  refine ⟨u, hu, fun k => ?_⟩
  simpa only [PowerSeries.coeff_mk, P, E, LinearMap.comp_apply, LinearMap.mulLeft_apply, hStage]
    using congrArg (PowerSeries.coeff k) h

end TiltedIsing.Impl.RG.Packet3
