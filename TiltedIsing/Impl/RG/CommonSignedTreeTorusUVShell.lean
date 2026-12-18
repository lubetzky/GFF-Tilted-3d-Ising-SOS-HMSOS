-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Tactic

/-! # The sourced compensated UV polynomial and its first regular shell

Use the moving outer first-integration insertion with its free edge
sources, then the native infrared chart. Both the UV polynomial and
the first shell moment are unnormalized in their exterior vacuum
coordinate. The free Gaussian prefactors are separate.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Filter Weak51
open scoped Classical Topology FirstSourceGaussianBanach

private noncomputable def jointExteriorExp {n d : ℕ}
    (V : GaussianExternalAlgebra n d) : GaussianExternalAlgebra n d :=
  let topologicalRing := @NonUnitalSeminormedRing.toIsTopologicalRing
    (GaussianExternalAlgebra n d) inferInstance
  @NormedSpace.exp _ _ _ topologicalRing V

private theorem jointExteriorExp_parity {n d : ℕ} (V : GaussianExternalAlgebra n d)
    (hV : parityMap (GeneratorSpace n × GeneratorSpace d) V = V) :
    parityMap (GeneratorSpace n × GeneratorSpace d) (jointExteriorExp V) =
      jointExteriorExp V := by
  let J := GaussianExternalAlgebra n d
  let jointRing : NormedRing J := FirstSourceGaussianBanach.jointRing n d
  let jointAlgebra : NormedAlgebra ℂ J := FirstSourceGaussianBanach.jointAlgebra n d
  let jointTopRing : IsTopologicalRing J :=
    @NonUnitalSeminormedRing.toIsTopologicalRing J inferInstance
  let jointTopAdd : IsTopologicalAddGroup J :=
    @IsTopologicalRing.isTopologicalAddGroup J _ _ jointTopRing
  let jointBoundedSmul : IsBoundedSMul ℂ J :=
    IsBoundedSMul.of_norm_smul_le jointAlgebra.norm_smul_le
  let jointSmul : ContinuousSMul ℂ J := IsBoundedSMul.continuousSMul
  let P : J →ₐ[ℂ] J := parityMap (GeneratorSpace n × GeneratorSpace d)
  have hP : Continuous P := P.toLinearMap.continuous_of_finiteDimensional
  let jointRationalAlgebra : NormedAlgebra ℚ J := NormedAlgebra.restrictScalars ℚ ℂ J
  have h := NormedSpace.map_exp P hP (V : J)
  change P (jointExteriorExp V) = jointExteriorExp (P V) at h
  rw [show P V = V from hV] at h
  exact h

private theorem map_even {n d : ℕ} (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {Z : Algebra n} (hZ : GrassmannEven Z) : GrassmannEven (ExteriorAlgebra.map L Z) := by
  rw [grassmannEven_iff_parityMap, parityMap_exteriorMap, (grassmannEven_iff_parityMap Z).mp hZ]

private theorem shellMoment_even {n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {Z : Algebra n} (hZ : GrassmannEven Z) : GrassmannEven (finiteVolumeShellMoment C ξ ψ Z) := by
  let L := ξ.prod ψ
  have h : (parityMap (GeneratorSpace m × GeneratorSpace d)).comp (ExteriorAlgebra.map L) =
      (ExteriorAlgebra.map L).comp (parityMap (GeneratorSpace n)) := by
    simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.id_comp, LinearMap.comp_id]
  apply externalCovarianceFunctional_even
  rw [show parityMap _ (ExteriorAlgebra.map L Z) =
      ExteriorAlgebra.map L (parityMap (GeneratorSpace n) Z) from DFunLike.congr_fun h Z,
    (grassmannEven_iff_parityMap Z).mp hZ]

private theorem quadraticExp_even {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) :
    GrassmannEven (bilinearExp n J) := by
  have hnil : IsNilpotent (bilinearForm n J) := ⟨_, bilinearForm_pow_eq_zero J⟩
  rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, grassmannEven_iff_parityMap,
    IsNilpotent.map_exp hnil, (grassmannEven_iff_parityMap _).mp (bilinearForm_even J)]

/-- The sourced moving UV polynomial on the actual shifted grid. The
physical insertion is integrated against the outer fast covariance,
then multiplied by the compensating quadratic factor on the outer
slow grid. The covariance correction integrates the difference of
the outer and native low-passes before projecting to the native grid. See §5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`]; Lemma 5.27 [`lem:moving-first-integration`]. -/
@[expose] noncomputable def physicalTorusCompensatedUVPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) : Algebra G.modes :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let P := sourceFastSetup S.family S.member
  let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out marks
    (torusFirstStepProjectSources T E X)
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
  let project := G.projection O 0
  let J := Matrix.diagonal fun i =>
    witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let topologicalRing := @NonUnitalSeminormedRing.toIsTopologicalRing
    (GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) inferInstance
  let exterior := @NormedSpace.exp _ _ _ topologicalRing V
  let outer := ExteriorAlgebra.map (project.comp ((firstBulkDualGeneratorMap G.modes).comp φ))
    (externalCovarianceFunctional C exterior) *
    ExteriorAlgebra.map project (bilinearExp G.modes J)
  let correction := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
  finiteVolumeShellMoment correction LinearMap.id (G.projection D 0) outer

/-- The actual UV source polynomial is even. Each interacting pattern
and each free-edge source has even degree, and both Gaussian integrations
preserve parity on the surviving fields. -/
theorem physicalTorusCompensatedUVPolynomial_even
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    GrassmannEven (physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X) := by
  unfold physicalTorusCompensatedUVPolynomial
  dsimp only
  apply shellMoment_even
  refine (map_even _ ?_).mul (map_even _ (quadraticExp_even _))
  apply externalCovarianceFunctional_even
  apply jointExteriorExp_parity
  rw [lastModeSampledSourceSpatialInput, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => torusFirstTreesPhysicalSiteInput_parity _ _ _ _ _ _ _)

/-- The first regular moment of the UV polynomial. The outgoing generators
are restricted to the nonzero cutoff support. An exact relative zero is
a surviving field with zero shell covariance. -/
@[expose] noncomputable def physicalTorusFirstShellMoment {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) (Z : Algebra G.modes) : Algebra G.modes :=
  finiteVolumeShellMoment (physicalTorusGridMatrix G A 0 (fun _ => (v, 0))) LinearMap.id
    (G.projection (physicalNativeShellChart A) 1) Z

/-- The first physical shell factors its UV vacuum before exponentiating
the incoming finite connected interaction, even at a singular twist.
The equality is in the original shifted-grid exterior algebra after
survivor restriction. -/
theorem physicalTorusFirstShellMoment_eq_of_uvVacuum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) (Z : Algebra G.modes) (hZ : GrassmannEven Z)
    (hUV : grassmannScalarPart G.modes Z ≠ 0) :
    let u := grassmannScalarPart G.modes Z
    let V := finiteVolumeConnectedInteraction (u⁻¹ • Z)
    IsNilpotent V ∧
      physicalTorusFirstShellMoment G A v Z =
        u • physicalTorusFirstShellMoment G A v (IsNilpotent.exp V) :=
  finiteVolumeShellMoment_eq_uvVacuum_smul _ _ _ Z hZ hUV

/-- On each fixed finite grid the unnormalized regular vacuum is nonzero
in a neighborhood of the free UV polynomial. The UV vacuum itself is
nonzero on the same neighborhood. -/
theorem physicalTorusFirstShellMoment_vacuum_ne_zero_near_one {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) :
    ∀ᶠ Z : Algebra G.modes in 𝓝 1,
      grassmannScalarPart G.modes Z ≠ 0 ∧
        grassmannScalarPart G.modes (physicalTorusFirstShellMoment G A v Z) ≠ 0 := by
  let C := physicalTorusGridMatrix G A 0 (fun _ => (v, 0))
  let P := G.projection (physicalNativeShellChart A) 1
  let L : Algebra G.modes →ₗ[ℂ] Algebra G.modes := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace G.modes →ₗ[ℂ]
      GeneratorSpace G.modes).prod P)).toLinearMap
  let s := grassmannScalarPart G.modes
  have hL : L 1 = 1 := by
    change externalCovarianceFunctional C (ExteriorAlgebra.map _ 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have hs : s 1 = 1 := referenceUV_scalarPart_one _
  have hsl : (s.comp L) 1 = 1 := by rw [LinearMap.comp_apply, hL, hs]
  let shellNormedRing := FirstSourceGaussianBanach.externalRing G.modes
  let shellNormedAlgebra := FirstSourceGaussianBanach.externalAlgebra G.modes
  let shellTopologicalAdd : IsTopologicalAddGroup (Algebra G.modes) :=
    @IsTopologicalRing.isTopologicalAddGroup (Algebra G.modes) _ _
      (@NonUnitalSeminormedRing.toIsTopologicalRing (Algebra G.modes) inferInstance)
  let shellBoundedSMul : IsBoundedSMul ℂ (Algebra G.modes) :=
    IsBoundedSMul.of_norm_smul_le shellNormedAlgebra.norm_smul_le
  let shellSMul : ContinuousSMul ℂ (Algebra G.modes) :=
    IsBoundedSMul.continuousSMul
  have hUV := s.toContinuousLinearMap.continuous.continuousAt (x := (1 : Algebra G.modes))
  have hShell := (s.comp L).toContinuousLinearMap.continuous.continuousAt
    (x := (1 : Algebra G.modes))
  exact (hUV.eventually_ne
      (show s 1 ≠ 0 by rw [hs]; exact one_ne_zero)).and
    (hShell.eventually_ne
      (show (s.comp L) 1 ≠ 0 by rw [hsl]; exact one_ne_zero))

/-- The physical projection to the nonzero cutoff support is the
restriction of the adapted geometric mode projection. The former also
annihilates boundary modes where the profile vanishes. -/
theorem physicalTorusFirstShellMoment_eq_project_adapted {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) (Z : Algebra G.modes) :
    let D := physicalNativeShellChart A
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) ∘ G.grid
    let C := physicalTorusGridMatrix G A 0 (fun _ => (v, 0))
    let P := G.projection D 1
    let Q := finiteVolumeActiveModeProjection (finiteVolumeAdaptedActiveModes D 1 q)
    physicalTorusFirstShellMoment G A v Z =
      ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id Q Z) := by
  intro D q C P Q
  have hPQ : P.comp Q = P := finiteVolumeActiveModeProjection_comp _ _
    (coefficientRgRetainedCutoffModes_subset_adaptedActiveModes D 1 q)
  have hcomp : (LinearMap.id : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes).prod P =
      (LinearMap.id.prodMap P).comp (LinearMap.id.prod Q) := by
    conv_lhs => rw [← hPQ]
    ext x <;> rfl
  unfold physicalTorusFirstShellMoment
  change finiteVolumeShellMoment C LinearMap.id P Z =
    ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id Q Z)
  unfold finiteVolumeShellMoment
  rw [hcomp, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    externalCovarianceFunctional_naturality_of_invariant C LinearMap.id P (by simp)]

end TiltedIsing.Impl.RG.Packet3
