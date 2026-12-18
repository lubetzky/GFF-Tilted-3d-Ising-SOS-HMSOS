-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneSectionLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneBareWindow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldBareScale
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNormalization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import Mathlib.Tactic

/-! # The cutoff-zero field limit on one original image fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance uvPlaneBareLimitRing (m : ℕ) : IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

noncomputable local instance uvPlaneBareLimitSMul (m : ℕ) : ContinuousSMul ℂ (Algebra m) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra m).norm_smul_le).continuousSMul

/-- The cutoff-zero projected moment converges to the signed rooted
bare rows on the same supported relative image. -/
theorem allWord_cutoffZeroFieldReadout_tendsto_bare_of_reserves
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    {C : FirstStepFamilyConstants} (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    {κ σ Ci Cg : ℝ}
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ σ Ci Cg)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    {q : ℕ} (marks : Fin (q+1) → CoefficientRgEdge) (γ : Fin q → rgPeriodLattice T.basis)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, torusFirstStepModeCoordinates (site (loc x)) =
      torusFirstStepModeCoordinates x.1)
    (I : Finset (Fin (2*G.modes))) (hI : I.Nonempty)
    (u : ℝ) (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C.ordinaryMass) u white black)
    (Lbare : ℕ+) (Mbare : Dimers.PlaneHoneycombMatching) (mBare aBare : ℝ)
    (hmBare : 0 ≤ mBare) (haBare : 0 < aBare)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch Lbare Mbare c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ mBare) :
    let X := allWordPlanarWindowPolynomial D β ξ K.weights (vacuumLiftedSourceEdge T marks γ) window loc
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
    let read Y := ((q+1).factorial : ℂ)⁻¹ * (monomialBasis G.modes).coord I
      (iteratedFDeriv ℂ (q+1) (normalized ∘ Y) 0 (allWordCoordinateDirection (q+1)))

    let H (k : ℕ) := Σ owner : Fin (q+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T marks owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O marks
      x.2.1 x.2.2.1 x.2.2.2 0 I
    (∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights Lbare Mbare black u mBare aBare c P)
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O 0)) x ≠ ⊤) →
    gaussianCovarianceFunctional C₀ (X 0) ≠ 0 →
    Summable (fun x => ‖row x‖) →
    Tendsto (fun V : Finset Pt => read (M V)) atTop
      (𝓝 (∑' k : ℕ, ∑' x : {i : H k // i.2.1.val.2 = γ ∧
        Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ window}, row ⟨k,x.val⟩)) := by
  classical
  intro X C₀ r b w L J fast g emit M normalized read H row hRoot hBase hAbs
  let lifted := vacuumLiftedSourceEdge T marks γ
  let s := torusFirstStepModeCoordinates ∘ site
  have hsite' (x : HexVertex) (hx : x ∈ window) : site (loc x) = x.1 :=
    torusFirstStepModeCoordinates.injective (hsite x hx)
  obtain ⟨E₀,hB,hW,hLim⟩ := allWord_cutoffZeroFieldReadout_tendsto_of_memberReserves
    D β ξ G S O hO K hF hscale hboundary hsep hprofile hfast hM₀ hM gc m ix
    lifted window site loc I hBase
  have hr : r ≠ 0 :=
    (vacuumPlanarSpatial_originalFieldColourNormalization T G.twist C.scale C.scale_pos).1
  let scale (s : ℂ) (i j : Fin n) := if i = j then s else 0
  let U := firstStepGaussianLinearGeneratorMap (scale r⁻¹) (scale r)
  let E := E₀.comp U
  have hB' (i : Fin n) : U (blackVector i) = r⁻¹ • blackVector i := by
    unfold U
    rw [firstStepGaussianLinearGeneratorMap_black]
    simp [scale,ite_smul]
  have hW' (i : Fin n) : U (whiteVector i) = r • whiteVector i := by
    unfold U
    rw [firstStepGaussianLinearGeneratorMap_white]
    simp [scale,ite_smul]
  have hwave (x : HexVertex) (hx : x ∈ window) :
      E (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
        physicalFieldBarePlanarRetainedWave G S O 0 x := by
    cases hc : x.2
    · simp only [hc,Bool.false_eq_true,ite_false]
      change E₀ (U (blackVector (loc x))) = _
      rw [hB',map_smul,hB,smul_smul,inv_mul_cancel₀ hr,one_smul]
      exact congrArg (physicalFieldBarePlanarRetainedWave G S O 0)
        (Prod.ext (hsite' x hx) hc.symm)
    · simp only [hc,ite_true]
      change E₀ (U (whiteVector (loc x))) = _
      rw [hW',map_smul,hW,smul_smul,mul_inv_cancel₀ hr,one_smul]
      exact congrArg (physicalFieldBarePlanarRetainedWave G S O 0)
        (Prod.ext (hsite' x hx) hc.symm)
  have hScale (x : HexVertex) (hx : x ∈ window) :
      let v := if x.2 then whiteVector (loc x) else blackVector (loc x)
      E₀ v = (if x.2 then r⁻¹ else r) • E v := by
    dsimp only
    rw [hwave x hx]
    cases hc : x.2
    · simp only [hc,Bool.false_eq_true,ite_false]
      have hx' : ((site (loc x),false) : HexVertex) = x := Prod.ext (hsite' x hx) hc.symm
      have he := congrArg (physicalFieldBarePlanarRetainedWave G S O 0) hx'
      exact (hB (loc x)).trans (congrArg (r • ·) he)
    · simp only [hc,ite_true]
      have hx' : ((site (loc x),true) : HexVertex) = x := Prod.ext (hsite' x hx) hc.symm
      have he := congrArg (physicalFieldBarePlanarRetainedWave G S O 0) hx'
      exact (hW (loc x)).trans (congrArg (r⁻¹ • ·) he)
  have hRoot' := allWord_windowOrderMajorant_of_rootedActivity
    Q S O 0 K hfast u white black hGram Lbare Mbare mBare aBare hmBare haBare.le
    hdet hlocal hmass lifted haBare window s loc hsite hRoot
  obtain ⟨R,B,hR,hSum,hMajor⟩ := hRoot'
  have he := allWord_fieldBareWindow_rescale_of_scalarDisc
    D β ξ K.weights lifted window loc C₀ E₀ E Lbare Mbare r hr hScale I hI R hR B hSum hMajor hBase
  have hBare := allWord_fieldBareWindow_hasSum_cutoffZero_of_rootedActivity Q G S O K hfast
    u white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass marks γ
    window s loc E hsite hwave I hI hRoot hBase hAbs
  have hS : (∑' k, ∑' x : {i : H k // i.2.1.val.2 = γ ∧
      Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ window}, row ⟨k,x.val⟩) = _ :=
    hBare.summable.tsum_sigma.symm.trans hBare.tsum_eq
  let coord := ((monomialBasis G.modes).coord I).toContinuousLinearMap
  have hG (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes) :
      AnalyticAt ℂ (normalized ∘ (fun t => finiteVolumeShellMoment C₀ LinearMap.id E (X t))) 0 := by
    let Y t := finiteVolumeShellMoment C₀ LinearMap.id E (X t)
    let F := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id E
    have hX := (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      (allWord_outerInsertion_analyticAt D β ξ K.weights lifted window loc 0)
    have hY : AnalyticAt ℂ Y 0 := (F.analyticAt _).comp hX
    have hb : grassmannScalarPart G.modes (Y 0) ≠ 0 := by
      unfold Y
      rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
      exact hBase
    have hN := allWord_fieldNormalized_analyticAt Y 0 hY hb
    change AnalyticAt ℂ (fun t => finiteVolumeConnectedInteraction
      ((grassmannScalarPart G.modes (Y t))⁻¹ • Y t)) 0
    exact allWord_connected_analyticAt_of_normalized _ _ hN
  have hm (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace G.modes) :
      coord (iteratedFDeriv ℂ (q+1) (normalized ∘
        (fun t => finiteVolumeShellMoment C₀ LinearMap.id E (X t))) 0
        (allWordCoordinateDirection (q+1))) =
      iteratedFDeriv ℂ (q+1) (coord ∘ normalized ∘
        (fun t => finiteVolumeShellMoment C₀ LinearMap.id E (X t))) 0
        (allWordCoordinateDirection (q+1)) := by
    exact (DFunLike.congr_fun (coord.iteratedFDeriv_comp_left (i := q+1) (n := ⊤)
      (hG E).contDiffAt le_top) (allWordCoordinateDirection (q+1))).symm
  have hLim' := hLim.const_mul (((q+1).factorial : ℂ)⁻¹)
  refine hLim'.trans_eq ?_
  apply congrArg nhds
  rw [hS]
  change ((q+1).factorial : ℂ)⁻¹ * coord (iteratedFDeriv ℂ (q+1) _ 0
    (allWordCoordinateDirection (q+1))) = _
  exact congrArg (((q+1).factorial : ℂ)⁻¹ * ·) ((hm E₀).trans he)

end TiltedIsing.Impl.RG.Packet3

