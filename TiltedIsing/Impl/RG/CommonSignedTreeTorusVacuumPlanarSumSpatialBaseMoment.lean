-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity

/-! # Nonvanishing of the correction normalization on large spatial sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped Topology

/-- Absorbing the localized quadratic form at the first cutoff also supplies
the nonzero scalar used to normalize the finite connected interaction. -/
theorem vacuumPlanarSpatial_baseMoment_eventually_ne_zero
    {I : Type*} (F : Filter I) {n : ℕ} (m : I → ℕ)
    (fast : Matrix (Fin n) (Fin n) ℂ)
    (B W : (t : I) → Fin n → Fin (m t) → ℂ)
    (C J : (t : I) → Matrix (Fin (m t)) (Fin (m t)) ℂ)
    (Z : Algebra n) (G : Matrix (Fin n) (Fin n) ℂ) :
    let A t := 1 + (J t).transpose * C t
    let K t := C t * (A t)⁻¹
    let site t := fast + Matrix.of (fun i k => ∑ u, ∑ v, B t i u * K t u v * W t k v)
    let Y t := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) Z * bilinearExp (m t) (J t)
    (∀ᶠ t in F, (A t).det ≠ 0) →
    (∀ i k, Tendsto (fun t => site t i k) F (𝓝 (G i k))) →
    gaussianCovarianceFunctional G Z ≠ 0 →
    ∀ᶠ t in F, grassmannScalarPart (m t)
      (finiteVolumeShellMoment (C t) LinearMap.id LinearMap.id (Y t)) ≠ 0 := by
  intro A K site Y hdet hsite hbase
  have hnonzero := (firstBulkGaussian_tendsto_of_covariance site G hsite Z).eventually_ne hbase
  filter_upwards [hdet, hnonzero] with t hd hs
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have h := vacuumPlanarMatrixAbsorption (C t) (J t)
    (finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) Z) hd
  change gaussianCovarianceFunctional (C t) (Y t) = (A t).det *
    gaussianCovarianceFunctional (K t) (finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) Z) at h
  rw [h]
  apply mul_ne_zero hd
  have hLift := physicalTorusLiftedSiteVacuum_eq_add_covariance fast (K t)
    (firstStepGaussianLinearGeneratorMap (B t) (W t)) LinearMap.id (B t) (W t)
    (LinearMap.id_comp _) Z
  simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply, finiteVolumeShellMoment, site] using
    hLift.trans_ne hs

end TiltedIsing.Impl.RG.Packet3

