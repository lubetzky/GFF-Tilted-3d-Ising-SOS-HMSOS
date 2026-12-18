-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldEmittedColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionJetLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBasedLogLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldMomentLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionJetLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # All labelled positive field derivatives on finite absorbed sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Matrix Topology RightActions

noncomputable local instance allWordFieldSectionRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordFieldSectionSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- A positive labelled word derivative passes through convergence of the
absorbed covariance and emitted maps. The constant residual cancels. -/
theorem allWord_fieldSectionJet_tendsto_of_shellData
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {n d : ℕ}
    (C : J → Matrix (Fin n) (Fin n) ℂ) (C₀ : Matrix (Fin n) (Fin n) ℂ)
    (emit : J → GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (emit₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Z : A → Algebra n) (x : A) (q : ℕ) (v : Fin (q+1) → A)
    (hZ : AnalyticAt ℂ Z x) (hC : Tendsto C l (𝓝 C₀))
    (hEmit : ∀ a : GeneratorSpace n, Tendsto (fun j => emit j a) l (𝓝 (emit₀ a)))
    (R : J → Algebra d) (δ : J → ℂ) (hδ : ∀ j, δ j ≠ 0)
    (hR : ∀ j, IsNilpotent (R j)) (hRe : ∀ j, GrassmannEven (R j))
    (I : Finset (Fin (2*d))) :
    let Y j t := finiteVolumeShellMoment (C j) LinearMap.id (emit j) (Z t)
    let Y₀ t := finiteVolumeShellMoment C₀ LinearMap.id emit₀ (Z t)
    let M j t := δ j • (IsNilpotent.exp (R j) * Y j t)
    let log (y : Algebra d) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart d y)⁻¹ • y)
    let read (g : A → Algebra d) :=
      (monomialBasis d).coord I (iteratedFDeriv ℂ (q+1) (log ∘ g) x v)
    (∀ t, GrassmannEven (Z t)) →
    grassmannScalarPart d (Y₀ x) ≠ 0 →
    Tendsto (fun j => read (M j)) l (𝓝 (read Y₀)) := by
  intro Y Y₀ M log read hEven hBase
  let B (j : J) := vacuumPlanarSpatial_shellMomentLinear (C j) LinearMap.id (emit j)
  let B₀ := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id emit₀
  have hAnalytic (j : J) : AnalyticAt ℂ (Y j) x := (B j).analyticAt _ |>.comp hZ
  have hAnalytic₀ : AnalyticAt ℂ Y₀ x := (B₀.analyticAt _).comp hZ
  have hB a : Tendsto (fun j => B j a) l (𝓝 (B₀ a)) :=
    fieldMomentLimit_shellMoment C C₀ emit emit₀ hC hEmit a
  have hSub (c : OrderedFinpartition (q+1)) (p : Fin c.length) :
      Tendsto (fun j => iteratedFDeriv ℂ (c.partSize p) (Y j) x (v ∘ c.emb p)) l
        (𝓝 (iteratedFDeriv ℂ (c.partSize p) Y₀ x (v ∘ c.emb p))) := by
    let a := iteratedFDeriv ℂ (c.partSize p) Z x (v ∘ c.emb p)
    have hb (L : Algebra n →L[ℂ] Algebra d) :
        iteratedFDeriv ℂ (c.partSize p) (L ∘ Z) x (v ∘ c.emb p) = L a := by
      exact DFunLike.congr_fun
        (L.iteratedFDeriv_comp_left (n := ⊤) hZ.contDiffAt (i := c.partSize p) le_top)
        (v ∘ c.emb p)
    convert hB a using 1
    · exact funext (fun j => hb (B j))
    · exact congrArg nhds (hb B₀)
  have hLog : AnalyticAt ℂ log (Y₀ x) := by
    have hN := allWord_fieldNormalized_analyticAt id (Y₀ x) analyticAt_id hBase
    exact allWord_connected_analyticAt_of_normalized _ _ hN
  have hRead := allWord_iteratedFDeriv_comp_tendsto_of_subwords Y Y₀ log
    (Eventually.of_forall hAnalytic) hAnalytic₀ hLog (hB (Z x)) (q+1) v hSub
  let coord := (monomialBasis d).coord I
  have hCoord : Continuous coord := coord.continuous_of_finiteDimensional
  have hResult : Tendsto (fun j => read (Y j)) l (𝓝 (read Y₀)) :=
    hCoord.continuousAt.tendsto.comp hRead
  have hε : Continuous (grassmannScalarPart d) :=
    (grassmannScalarPart d).continuous_of_finiteDimensional
  have hNZ := fieldSectionJet_nonzeroNear (fun j t => grassmannScalarPart d (Y j t)) x
    (grassmannScalarPart d (Y₀ x)) (fun j => hε.continuousAt.comp (hAnalytic j).continuousAt)
    hBase (hε.continuousAt.tendsto.comp (hB (Z x)))
  refine hResult.congr' ?_
  filter_upwards [hNZ] with j hj
  have hEq : log ∘ M j =ᶠ[𝓝 x] (fun t => R j + log (Y j t)) := by
    filter_upwards [hj] with t ht
    exact vacuumPlanarSpatial_connectedInteraction_scaled_residual
      (R j) (Y j t) (δ j) (hδ j) (hR j) (hRe j)
      (shellMoment_even (C j) LinearMap.id (emit j) (hEven t)) ht
  have hDeriv : iteratedFDeriv ℂ (q+1) (log ∘ M j) x =
      iteratedFDeriv ℂ (q+1) (log ∘ Y j) x := by
    rw [(hEq.iteratedFDeriv ℂ (q+1)).eq_of_nhds, iteratedFDeriv_succ_eq_comp_right,
      iteratedFDeriv_succ_eq_comp_right]
    congr 2
    exact funext fun _ => fderiv_const_add (R j)
  exact congrArg (fun D : ContinuousMultilinearMap ℂ (fun _ : Fin (q+1) => A) (Algebra d) =>
    coord (D v)) hDeriv.symm

/-- On a fixed site window every positive marked field readout
converges with the same absorbed covariance and emitted waves. -/
theorem allWord_cutoffOneFieldReadout_tendsto_of_memberReserves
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
    {M κ Ci Cg Cp Ci' Cg' Cp' : ℝ} (hM₀ : 0 ≤ M)
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    {q : ℕ} (marks : Fin (q+1) → CoefficientRgEdge) (W : Finset HexVertex)
    {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (I : Finset (Fin (2*G.modes))) :
    let X := allWordPlanarWindowPolynomial D β ξ K.weights marks W loc
    let C₀ : Matrix (Fin n) (Fin n) ℂ := fun u v =>
      physicalVacuumNativeLatticeRow S.family S.member O 1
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
    let h V := vacuumPlanarSpatial_nativeSectionMatrix O V (ix V)
    let emit V := (G.projection (physicalNativeShellChart (movingNativeChart O)) 1).comp
      (vacuumPlanarSpatial_gridEmit G O V (ix V))
    let M V t := finiteVolumeShellMoment (h V) LinearMap.id (emit V)
      (finiteVolumeShellMoment (g V) LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id (L V) (X t) * bilinearExp (m V) (J V)))
    let normalized (y : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes y)⁻¹ • y)
    let read Y := (monomialBasis G.modes).coord I
      (iteratedFDeriv ℂ (q+1) (normalized ∘ Y) 0 (allWordCoordinateDirection (q+1)))
    gaussianCovarianceFunctional C₀ (X 0) ≠ 0 →
    ∃ E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes,
      (∀ i, E (blackVector i) = r • physicalFieldBarePlanarRetainedWave G S O 1 (site i,false)) ∧
      (∀ i, E (whiteVector i) = r⁻¹ • physicalFieldBarePlanarRetainedWave G S O 1 (site i,true)) ∧
      Tendsto (fun V : Finset Pt => read (M V)) atTop
        (𝓝 (read (fun t => finiteVolumeShellMoment C₀ LinearMap.id E (X t)))) := by
  intro X C₀ r b w L J fast g h emit Q normalized read hBase
  let s := torusFirstStepModeCoordinates ∘ site
  let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V (ix V)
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
    tendsto_pi_nhds.mpr (fun u => tendsto_pi_nhds.mpr (fun v => hSite.2 1 u v))
  have hBlack (i : Fin n) : Tendsto (fun V => E V (blackVector i)) atTop
      (𝓝 (r • physicalFieldBarePlanarRetainedWave G S O 1 (site i,false))) :=
    vacuumPlanarSpatial_cutoffOneEmittedColumn_tendsto
      G S O hO K hF hscale hboundary hsep hprofile hM hShell m ix site i false
  have hWhite (i : Fin n) : Tendsto (fun V => E V (whiteVector i)) atTop
      (𝓝 (r⁻¹ • physicalFieldBarePlanarRetainedWave G S O 1 (site i,true))) :=
    vacuumPlanarSpatial_cutoffOneEmittedColumn_tendsto
      G S O hO K hF hscale hboundary hsep hprofile hM hShell m ix site i true
  obtain ⟨E₀,hb,hw,hE⟩ := vacuumPlanarSpatial_emittedMap_tendsto_of_columns E _ _ hBlack hWhite
  let δ V := (U V).det
  let residue V := ExteriorAlgebra.map (emit V) (bilinearForm (m V) (A V))
  have hδ (V : Finset Pt) : δ V ≠ 0 := hSite.1 V 1
  have hNil (V : Finset Pt) : IsNilpotent (residue V) :=
    IsNilpotent.map ⟨_,bilinearForm_pow_eq_zero (A V)⟩ (ExteriorAlgebra.map (emit V))
  have hEven (V : Finset Pt) : GrassmannEven (residue V) :=
    map_even (emit V) (bilinearForm_even (A V))
  have hEq (V : Finset Pt) :
      Q V = fun t => δ V • (IsNilpotent.exp (residue V) *
        finiteVolumeShellMoment (Csite V) LinearMap.id (E V) (X t)) := by
    funext t
    have he := (vacuumPlanarSpatial_cutoffOneProjectedFieldMoment_eq
      G S O K hM s V (ix V) (X t)).2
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

