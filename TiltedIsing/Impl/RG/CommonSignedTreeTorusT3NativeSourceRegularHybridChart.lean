-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # The hybrid prepared vacuum order as a grid contraction series

Piece (i) of the sourced one-shell defect. The connected vacuum coefficients
of torus shell `k` read from the hybrid prepared input
`physicalT3HybridPrepared G A k W` (the retained part of the phased
periodization of a raw sourced kernel `W`) are the scalar parts of the grid
log coefficients of the unprojected periodized polynomial, with the grid
covariance of shell `k`. The retained projection drops out because the
covariance of shell `k` vanishes off the retained modes. This is the sourced
analogue of `physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection`; no
translation covariance of `W` is used. On a matched native trajectory the
covariance is the grid covariance of `T.shells k`, and on summable inputs the
periodized polynomial is the sampled source polynomial.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

private theorem hybridMultiplier_zero_of_inactive
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ)
    (hzero : adaptedInfraredCutoff D j q = 0)
    (hnext : adaptedInfraredCutoff D (j + 1) q = 0) :
    criticalComplexShells D z false j w q = 0 := by
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, hzero, hnext, sub_self, Complex.ofReal_zero, zero_div, mul_zero]

/-- The Gaussian functional of a physical torus shell `j` does not see the
retained projection of shell `j`, for any history coordinates. -/
theorem physicalTorusGridMatrix_gaussian_project (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (X : Algebra G.modes) :
    gaussianCovarianceFunctional (physicalTorusGridMatrix G A j h)
        (ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) j) X) =
      gaussianCovarianceFunctional (physicalTorusGridMatrix G A j h) X := by
  classical
  let D := physicalNativeShellChart A
  let Γ := torusFirstStepModePeriodLattice T
  let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let S := coefficientRgRetainedCutoffModes D j q
  let g := criticalComplexShells D (physicalShellRatio h) false j
  have hC : physicalTorusGridMatrix G A j h =
      Matrix.diagonal (fun i => g (G.grid i).1 (q i)) :=
    physicalTorusGridMatrix_eq_grid G A j h
  change gaussianCovarianceFunctional _
    (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X) = _
  rw [hC]
  apply finiteVolumeActiveModeProjection_diagonal
  intro i hi
  have hzero : adaptedInfraredCutoff D j (q i) = 0 := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hnext : adaptedInfraredCutoff D (j + 1) (q i) = 0 := by
    by_contra hn
    exact hi (coefficientRgRetainedCutoffModes_succ_subset D j q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  exact hybridMultiplier_zero_of_inactive D j (physicalShellRatio h) (G.grid i).1
    (q i) hzero hnext

/-- The covariance of hybrid shell `k` does not see the retained projection
of shell `k`. -/
theorem physicalT3HybridCovariance_gaussian_project (k : ℕ) (X : Algebra G.modes) :
    gaussianCovarianceFunctional (physicalT3HybridCovariance G A u k)
        (ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k) X) =
      gaussianCovarianceFunctional (physicalT3HybridCovariance G A u k) X := by
  cases k with
  | zero => exact physicalTorusGridMatrix_gaussian_project G A 0 _ X
  | succ k => exact physicalTorusGridMatrix_gaussian_project G A (k + 1) _ X

/-- Piece (i). The order-`r` connected vacuum coefficient of torus shell `k`
read from the hybrid prepared input of a raw kernel `W` is the scalar part of
the grid log coefficient of the unprojected periodized polynomial
`(physicalKernelGrid G A).periodizedSource k W` with the covariance of shell
`k`. Every ordinary cumulant order is retained. -/
theorem physicalT3PreparedVacuumOrder_hybridPrepared_eq_grid (k : ℕ) (W : Raw) (r : ℕ) :
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPrepared G A k W) k r =
      grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
        (physicalT3HybridCovariance G A u k) LinearMap.id
        ((physicalKernelGrid G A).periodizedSource k W) r) := by
  set C := physicalT3HybridCovariance G A u k
  set Y := (physicalKernelGrid G A).periodizedSource k W
  set P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
  let E := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod
      (LinearMap.id : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes))).toLinearMap
  change firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) (P Y)) r =
      (grassmannScalarPart G.modes) (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E Y) r)
  rw [grassmannScalarPart_eq_augmentation]
  let aug : Algebra G.modes →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  change _ = aug (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E Y) r)
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  rw [firstSourceExternalMomentSeries_map]
  apply PowerSeries.ext
  intro n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [show aug (E (Y ^ n)) = grassmannScalarPart G.modes
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id (Y ^ n)) by
    rw [grassmannScalarPart_eq_augmentation]
    rfl]
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply, ← map_pow]
  exact physicalT3HybridCovariance_gaussian_project G A u k (Y ^ n)

/-- Piece (i), sampled form: on summable raw inputs the periodized polynomial
is the sampled source polynomial of `physicalKernelGrid G A`. -/
theorem physicalT3PreparedVacuumOrder_hybridPrepared_eq_sampled (k : ℕ) (W : Raw) (r : ℕ)
    (hW : ∀ d (a : Fin (d + 2) → JetLeg), Summable (fun x => ‖W (d + 2) a x‖)) :
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPrepared G A k W) k r =
      grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
        (physicalT3HybridCovariance G A u k) LinearMap.id
        ((physicalKernelGrid G A).source k W) r) := by
  rw [physicalT3PreparedVacuumOrder_hybridPrepared_eq_grid,
    GridModes.source_eq_periodizedSource _ k W hW]

end

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Piece (i) on a matched native trajectory: the hybrid prepared vacuum
order of torus shell `k` is the scalar grid contraction series of the
periodized raw input with the grid covariance of bulk shell `T.shells k`
(same index, no further premise beyond `T.IsMatched`). -/
theorem nativePreparedVacuumOrder_hybridPrepared_eq_shells
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (k : ℕ) (W : Raw) (r : ℕ) :
    physicalT3PreparedVacuumOrder G (movingNativeChart T.outer)
        (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated)
        (physicalT3HybridPrepared G (movingNativeChart T.outer) k W) k r =
      grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice S)
          (G.flavorTwist (movingNativeChart T.outer)) G.grid (T.shells k)) LinearMap.id
        ((physicalKernelGrid G (movingNativeChart T.outer)).periodizedSource k W) r) := by
  rw [physicalT3PreparedVacuumOrder_hybridPrepared_eq_grid,
    nativeHybridCovariance_eq_shells T hM G k]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

