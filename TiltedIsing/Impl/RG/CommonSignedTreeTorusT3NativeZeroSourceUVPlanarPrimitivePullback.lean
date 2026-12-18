-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge

/-! # Primitive activity before the cutoff-zero planar Gaussian pullback -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- At fixed finite sections, insert the same primitive activity before
the fast, correction and native moments. After factoring out the
unmarked determinant and surviving quadratic exponential, every
positive connected order is the absorbed original-site order. The same
finite Gaussian pullback gives the normalization at primitive order zero. -/
theorem physicalT3_nativeUVPlanarPrimitivePullback_of_denominator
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
    let Q := J - J * K.transpose * J
    let site := fast + Matrix.of (fun u v => ∑ i, ∑ j, b u i * K i j * w v j)
    let unabsorbed (Y : Algebra n) :=
      finiteVolumeShellMoment H LinearMap.id emit
        (finiteVolumeShellMoment C LinearMap.id LinearMap.id
          (finiteVolumeShellMoment fast LinearMap.id L Y * bilinearExp m J))
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod ((emit.comp R).comp L))).toLinearMap
    let factor := A.det • ExteriorAlgebra.map emit (bilinearExp m Q)
    let M := PowerSeries.mk (fun k => ((k.factorial : ℂ)⁻¹) • unabsorbed (X^k))
    let Z := firstSourceExternalMomentSeries absorbed X
    IsUnit factor ∧
    PowerSeries.constantCoeff M = factor ∧
    M = PowerSeries.C factor * Z ∧
    ∀ (U : PowerSeries (Algebra d)), PowerSeries.C factor * U = M →
      ∀ k,
        firstSourceOrdinaryLogCoefficient U (k+1) = firstSourceOrdinaryLogCoefficient Z (k+1) := by
  intro L A B K R Q site unabsorbed absorbed factor M Z
  have hFactor : M = PowerSeries.C factor * Z := by
    ext k
    simp only [M, Z, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    change ((k.factorial : ℂ)⁻¹) • unabsorbed (X^k) =
      factor * (((k.factorial : ℂ)⁻¹) • absorbed (X^k))
    have hPull := vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack
      fast C H J b w emit (X^k) hA
    change unabsorbed (X^k) = A.det •
      (ExteriorAlgebra.map emit (bilinearExp m Q) * absorbed (X^k)) at hPull
    rw [hPull]
    simp only [factor, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hResidual : IsUnit (bilinearExp m Q) := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    exact IsNilpotent.isUnit_exp ⟨_, bilinearForm_pow_eq_zero Q⟩
  have hDet : IsUnit (algebraMap ℂ (Algebra d) A.det) :=
    (isUnit_iff_ne_zero.mpr hA).map (algebraMap ℂ (Algebra d))
  have hUnit : IsUnit factor := by
    change IsUnit (A.det • ExteriorAlgebra.map emit (bilinearExp m Q))
    rw [Algebra.smul_def]
    exact hDet.mul (hResidual.map (ExteriorAlgebra.map emit))
  refine ⟨hUnit, ?_, hFactor, ?_⟩
  · rw [hFactor, map_mul, PowerSeries.constantCoeff_C]
    have hZ : PowerSeries.constantCoeff Z = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [Z, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_smul, pow_zero, absorbed, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_one]
      simpa only [map_one, one_mul, Reference.TwoBlock.gaussianCovarianceFunctional_one',
        one_smul] using externalCovarianceFunctional_separated site (1 : Algebra n) (1 : Algebra d)
    rw [hZ, mul_one]
  · intro U hU k
    have hEq : U = Z := (hUnit.map PowerSeries.C).mul_left_cancel (hU.trans hFactor)
    rw [hEq]

/-- The cutoff-zero covariance absorbed in the original site moment is
the correction line on the very same enumerated spatial section. -/
theorem physicalT3_nativeUVPlanarSectionCutoffZero_eq_correction
    (O : AdaptedInfraredCutoffData) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) :
    vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix =
      fun i j => (sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value
        ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val) := by
  rfl

end TiltedIsing.Impl.RG.Packet3
