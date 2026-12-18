-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm

/-! # The incoming physical projection in a regular torus shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The physical regular covariance vanishes on the modes dropped by
the exact incoming projector, including modes on the cutoff boundary. -/
theorem physicalT3GridMatrix_supported_on_incomingModes {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates k) :
    let D := physicalNativeShellChart A
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid
    ∀ i, i ∉ coefficientRgRetainedCutoffModes D k q → physicalTorusGridMatrix G A k h i i = 0 := by
  intro D q i hi
  have hzero (j : ℕ) (hj : i ∉ coefficientRgRetainedCutoffModes D j q) :
      adaptedInfraredCutoff D j (q i) = 0 := by
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hk := hzero k hi
  have hs := hzero (k + 1) fun hj => hi (coefficientRgRetainedCutoffModes_succ_subset D k q hj)
  rw [physicalTorusGridMatrix_eq_grid]
  simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
  change criticalComplexShells D (physicalShellRatio h) false k (G.grid i).1 (q i) = 0
  simp [criticalComplexShells, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff, hk, hs]

/-- The next exact projection already enforces the incoming active set
on surviving generators. -/
theorem physicalT3Projection_succ_comp {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData) (k : ℕ) :
    let D := physicalNativeShellChart A
    (G.projection D (k + 1)).comp (G.projection D k) = G.projection D (k + 1) :=
  finiteVolumeActiveModeProjection_comp _ _ (coefficientRgRetainedCutoffModes_succ_subset _ _ _)

/-- The incoming projection may be evaluated directly in the next
shell: vanishing covariance rows and columns handle paired slots,
and the outgoing projector handles surviving slots. -/
theorem physicalT3ShellMoment_map_incomingProjection {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates k) (U : Algebra G.modes) :
    let D := physicalNativeShellChart A
    let C := physicalTorusGridMatrix G A k h
    finiteVolumeShellMoment C LinearMap.id (G.projection D (k + 1))
        (ExteriorAlgebra.map (G.projection D k) U) =
      finiteVolumeShellMoment C LinearMap.id (G.projection D (k + 1)) U := by
  intro D C
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid
  let I := coefficientRgRetainedCutoffModes D k q
  let g i := C i i
  let P := G.projection D (k + 1)
  let Q := G.projection D k
  have hC : C = Matrix.diagonal g := by
    dsimp only [C, g]
    rw [physicalTorusGridMatrix_eq_grid]
    simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
  have hP : P.comp Q = P := physicalT3Projection_succ_comp G A k
  have hmap : (LinearMap.id.prod P).comp Q = Q.prod P := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (LinearMap.congr_fun hP x)
  rw [hC, finiteVolumeShellMoment, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap]
  exact finiteVolumeShellMoment_diagonal_project_noise I g
    (physicalT3GridMatrix_supported_on_incomingModes G A k h) P U

/-- Projection transport also holds for each formal connected order of
the shell. The proof works coefficient by coefficient in the moment
series, so the order cutoff requires only powers of finite polynomials. -/
theorem physicalT3ShellLogOrder_map_incomingProjection {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (h : ConditionalRenormalizedTreesHistoryCoordinates k) (U : Algebra G.modes) (r : ℕ) :
    let D := physicalNativeShellChart A
    let C := physicalTorusGridMatrix G A k h
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (G.projection D (k + 1)))).toLinearMap
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (ExteriorAlgebra.map (G.projection D k) U)) r =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E U) r := by
  intro D C E
  apply congrArg (fun f => firstSourceOrdinaryLogCoefficient f r)
  ext j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
  apply congrArg (fun X : Algebra G.modes => ((j.factorial : ℂ)⁻¹) • X)
  exact physicalT3ShellMoment_map_incomingProjection G A k h (U ^ j)

end TiltedIsing.Impl.RG.Packet3

