-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneAbsorbedMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldSectionLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarEmittedColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell

/-! # The cutoff-zero labelled field limit on a fixed site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Matrix Topology RightActions

noncomputable local instance uvPlaneCutoffZeroRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance uvPlaneCutoffZeroSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- On the original site window the positive labelled readout of the
planar correction converges with the absorbed covariance and the
cutoff-zero emitted waves. -/
theorem allWord_cutoffZeroFieldReadout_tendsto_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6*C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (hfast : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    {M κ σ Ci Cg : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ σ Ci Cg)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    {q : ℕ} (marks : Fin (q+1) → CoefficientRgEdge) (W : Finset HexVertex)
    {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (I : Finset (Fin (2*G.modes))) :
    let X := allWordPlanarWindowPolynomial D β ξ K.weights marks W loc
    let C₀ : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      physicalVacuumNativeLatticeRow S.family S.member O 0
        (torusFirstStepModeCoordinates (site u) - torusFirstStepModeCoordinates (site v))
    let r : ℂ := (Real.sqrt C.scale : ℂ) * (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)⁻¹ /
      (-((lastModeFourierNormalization T)⁻¹ * torusFirstStepModeGauge G.twist))
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
      (fun i x => (Real.sqrt C.scale : ℂ) *
        K.externalKernel S.member (torusFirstStepModeCoordinates (site i)-x.val))
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
      (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ *
        K.externalKernel S.member (x.val-torusFirstStepModeCoordinates (site i)))
    let L V := firstStepGaussianLinearGeneratorMap (b V) (w V)
    let J V := vacuumPlanarSpatial_windowCompensator (sourceFastSetup S.family S.member) V (ix V)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel S.member
      (torusFirstStepModeCoordinates (site u)-torusFirstStepModeCoordinates (site v))
    let g V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let emit V := (G.projection (physicalNativeShellChart (movingNativeChart O)) 0).comp
      (vacuumPlanarSpatial_gridEmit G O V (ix V))
    let M V t := finiteVolumeShellMoment (g V) LinearMap.id (emit V)
      (finiteVolumeShellMoment fast LinearMap.id (L V) (X t) * bilinearExp (m V) (J V))
    let normalized (y : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes y)⁻¹ • y)
    let read Y := (monomialBasis G.modes).coord I
      (iteratedFDeriv ℂ (q+1) (normalized ∘ Y) 0 (allWordCoordinateDirection (q+1)))
    gaussianCovarianceFunctional C₀ (X 0) ≠ 0 →
    ∃ E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes,
      (∀ i, E (blackVector i) = r • physicalFieldBarePlanarRetainedWave G S O 0 (site i,false)) ∧
      (∀ i, E (whiteVector i) = r⁻¹ • physicalFieldBarePlanarRetainedWave G S O 0 (site i,true)) ∧
      Tendsto (fun V : Finset Pt => read (M V)) atTop
        (𝓝 (read (fun t => finiteVolumeShellMoment C₀ LinearMap.id E (X t)))) := by
  intro X C₀ r b w L J fast g emit Q normalized read hBase
  let s := torusFirstStepModeCoordinates ∘ site
  let H := g
  let U V := 1 + (J V).transpose * H V
  let B V := 1 + H V * (J V).transpose
  let H' V := H V * (U V)⁻¹
  let R V := firstStepGaussianLinearGeneratorMap
    ((B V)⁻¹ : Matrix (Fin (m V)) (Fin (m V)) ℂ)
    ((U V).transpose⁻¹ : Matrix (Fin (m V)) (Fin (m V)) ℂ)
  let A V := J V - J V * (H' V).transpose * J V
  let E V := ((emit V).comp (R V)).comp (L V)
  let Csite V := fast + Matrix.of (fun u v => ∑ i, ∑ j, b V u i * H' V i j * w V v j)
  have hSite := vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves
    S.family S.member O hO K hF hscale hboundary hsep hprofile hfast M hM₀ hM s m ix
  have hC : Tendsto Csite atTop (𝓝 C₀) :=
    tendsto_pi_nhds.mpr (fun u => tendsto_pi_nhds.mpr (fun v => hSite.2 0 u v))
  have hBlack (i : Fin n) : Tendsto (fun V => E V (blackVector i)) atTop
      (𝓝 (r • physicalFieldBarePlanarRetainedWave G S O 0 (site i,false))) :=
    physicalT3_nativeUVPlanarEmittedColumn_tendsto_of_memberReserves
      G S O hO K hF hscale hboundary hsep hprofile hM gc m ix site i false
  have hWhite (i : Fin n) : Tendsto (fun V => E V (whiteVector i)) atTop
      (𝓝 (r⁻¹ • physicalFieldBarePlanarRetainedWave G S O 0 (site i,true))) :=
    physicalT3_nativeUVPlanarEmittedColumn_tendsto_of_memberReserves
      G S O hO K hF hscale hboundary hsep hprofile hM gc m ix site i true
  obtain ⟨E₀,hb,hw,hE⟩ := vacuumPlanarSpatial_emittedMap_tendsto_of_columns E _ _ hBlack hWhite
  let δ V := (U V).det
  let residue V := ExteriorAlgebra.map (emit V) (bilinearForm (m V) (A V))
  have hδ (V : Finset Pt) : δ V ≠ 0 := hSite.1 V 0
  have hNil (V : Finset Pt) : IsNilpotent (residue V) :=
    IsNilpotent.map ⟨_,bilinearForm_pow_eq_zero (A V)⟩ (ExteriorAlgebra.map (emit V))
  have hEven (V : Finset Pt) : GrassmannEven (residue V) :=
    map_even (emit V) (bilinearForm_even (A V))
  have hEq (V : Finset Pt) :
      Q V = fun t => δ V • (IsNilpotent.exp (residue V) *
        finiteVolumeShellMoment (Csite V) LinearMap.id (E V) (X t)) := by
    funext t
    have he := vacuumPlanarSpatial_correctionFieldMoment_eq_pulledBack fast (H V) (J V)
      (b V) (w V) (emit V) (X t) (hδ V)
    have hExp : ExteriorAlgebra.map (emit V) (bilinearExp (m V) (A V)) =
        IsNilpotent.exp (residue V) := by
      rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
      exact IsNilpotent.map_exp ⟨_,bilinearForm_pow_eq_zero (A V)⟩ _
    exact he.trans (congrArg (fun q => δ V •
      (q * finiteVolumeShellMoment (Csite V) LinearMap.id (E V) (X t))) hExp)
  have hScalar : grassmannScalarPart G.modes (finiteVolumeShellMoment C₀ LinearMap.id E₀ (X 0)) ≠ 0 := by
    rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
    exact hBase
  have hT := allWord_fieldSectionJet_tendsto_of_shellData Csite C₀ E E₀ X 0
    q (allWordCoordinateDirection (q+1))
    ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      (allWord_outerInsertion_analyticAt D β ξ K.weights marks W loc 0))
    hC hE residue δ hδ hNil hEven I
    (allWordPlanarWindowPolynomial_even D β ξ K.weights marks W loc) hScalar
  refine ⟨E₀,hb,hw, ?_⟩
  refine hT.congr' (Eventually.of_forall fun V => ?_)
  exact congrArg read (hEq V).symm

end TiltedIsing.Impl.RG.Packet3
