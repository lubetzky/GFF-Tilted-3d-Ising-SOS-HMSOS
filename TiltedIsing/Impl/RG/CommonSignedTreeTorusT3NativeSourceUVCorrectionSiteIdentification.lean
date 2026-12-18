-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVMemberSite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionCoordinates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import Mathlib.Tactic

/-! # The correction section tends to the difference of the two site scalars -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

/-- For a fixed original patch window, the signed correction row sum
tends to the difference of the compensated bare and fast based scalars.
The section lift reads the same physical sites on both sides. -/
theorem physicalT3_nativeUV_correctionSite_tendsto_of_subwordMass_and_memberReserves
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart F z O) (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (hF : F.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hFast : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (hEven : ∀ x, K.externalKernel z (-x) = K.externalKernel z x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O M₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 c.val
          (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U)
    {R : ℝ} (hR : 0 < R) (hsum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm
      (fun S b => movingFirstStepMarkedWindowCoefficient Q K L M sites z S b
        (W.image firstTreePatchVertexEquiv)) a c ρ < ⊤)
    {q : ℕ} (marks : Fin (q+1) → CoefficientRgEdge) :
    let P := sourceFastSetup F z
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let full : Matrix (Fin n) (Fin n) ℂ := fun u v => physicalVacuumNativeLatticeRow F z O 0 (s u - s v)
    let Z := allWordPlanarWindowPolynomial D β ξ K.weights marks W loc
    let read (f : (Fin (q+1) → ℂ) → ℂ) := ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
      (fun t => Complex.log (f t / f 0)) 0 (allWordCoordinateDirection (q+1))
    let W' := W.image firstTreePatchVertexEquiv
    let ordinary S := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let marked S b := movingFirstStepMarkedWindowCoefficient Q K L M sites z S b W'
    let J := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    let Uwin := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    (∀ (V : Finset Pt) (mask : Fin (q+1) → Bool),
      let e := List.ofFn (allWordSubword (q+1) mask marks)
      Summable (fun i => ‖bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V Uwin) e i‖)) →
    gaussianCovarianceFunctional fast (Z 0) ≠ 0 → gaussianCovarianceFunctional full (Z 0) ≠ 0 →
    Tendsto (fun V : Finset Pt => ∑' i,
      bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V Uwin) (List.ofFn marks) i) atTop
      (𝓝 (read (fun t => gaussianCovarianceFunctional full (Z t)) -
        read (fun t => gaussianCovarianceFunctional fast (Z t)))) := by
  classical
  intro P gc fast full Z read W' ordinary marked J Uwin hMass hFastVac hFullVac
  let m (V : Finset Pt) := Fintype.card (JetLeg × V)
  let ix (V : Finset Pt) : Fin (m V) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let X (t : Fin (q+1) → ℂ) := ∑ P ∈ vacuumPlanarWindowInputs W,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights marks t) P
  have hX := allWord_outerInsertion_analyticAt D β ξ K.weights marks W loc 0
  have hZ : AnalyticAt ℂ Z 0 := (NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX
  have hEvenZ : ∀ᶠ t in 𝓝 (0 : Fin (q+1) → ℂ), GrassmannEven (Z t) :=
    Eventually.of_forall (allWordPlanarWindowPolynomial_even D β ξ K.weights marks W loc)
  have hLim := physicalT3_nativeUV_memberCorrectionTaylor_tendsto_of_reserves F z O hO K hF hscale
    hboundary hsep hprofile hFast M₀ hM₀ hM s m ix 0 (allWordCoordinateDirection (q+1)) Z hZ hEvenZ
    hFastVac hFullVac
  refine hLim.congr' (Eventually.of_forall fun V => ?_)
  obtain ⟨d, hd, hIdx⟩ := vacuumPlanarSpatial_exists_compatiblePrefix sites V
  let cut := m V + Fintype.card (Fin 2 × V) + 1
  have hLift := vacuumPlanarSpatial_sectionLift_eq_physical K z s sites V (ix V) O.shell.p hIdx
  have hC : (fun i k : Fin (m V) =>
      gc.value ((ix V i).1,(ix V i).2.val) ((ix V k).1,(ix V k).2.val)) =
        vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V) := by
    unfold vacuumPlanarSpatial_sectionCutoffMatrix gc
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
  have hRows := physicalT3_nativeUV_correctionWindow_hasSum_of_subwordMass
    Q K z hEven L M sites W (d := d) loc s hsite V (ix V) hd P gc cut
    (by dsimp only [cut,m]; omega) (by dsimp only [cut]; omega) (by dsimp only [cut]; omega)
    a c U hU hbound hR hsum ρ hρ hw q marks
  dsimp only at hRows
  rw [hLift, hC] at hRows
  refine (hRows (hMass V) ?_).tsum_eq.symm
  let lift := firstStepGaussianLinearGeneratorMap
    (vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
      (fun i x => (Real.sqrt C.scale : ℂ) * K.externalKernel z (s i-x.val)))
    (vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
      (fun i x => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (x.val-s i)))
  change grassmannScalarPart (m V) (finiteVolumeShellMoment fast LinearMap.id lift (Z 0)) ≠ 0
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact hFastVac

end TiltedIsing.Impl.RG.Packet3
