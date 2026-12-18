-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOuterLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordScalarActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedSection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityNilpotent
import Mathlib.Tactic

/-! # The based fast scalar on the original labelled input window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped ContDiff ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance outerScalarRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance outerScalarSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem outerScalar_logOrder {n d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (r : ℕ) :
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod lift)).toLinearMap
    grassmannScalarPart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E X) r) =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (gaussianCovarianceFunctional fast) X) r := by
  intro E
  rw [grassmannScalarPart_eq_augmentation]
  change ExteriorAlgebra.algebraMapInv (firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries E X) r) = _
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext j
  simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  apply congrArg (((j.factorial : ℂ)⁻¹) • ·)
  have h := physicalTorusShellMoment_scalar fast LinearMap.id lift (X ^ j)
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply, grassmannScalarPart_eq_augmentation] at h
  exact h

private theorem outerScalar_signedCoordinate [LinearOrder FieldOccurrence]
    (sites : ℕ ≃ HexCoord) (d : ℕ) (Y : Algebra d) :
    initialEndpoint_exteriorBasis.coord ∅
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) Y) =
      grassmannScalarPart d Y := by
  have h := initialEndpoint_windowInteraction_coordinate sites d Y ∅
  have hsign : initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d ∅) = 1 := by
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign
      (initialEndpoint_windowTuple sites d ∅) (by
        intro i
        exact Fin.elim0 i)
    have hσ₁ : σ = 1 := by
      ext i
      exact Fin.elim0 i
    rw [hσ, hσ₁, map_one]
    simp
  simpa only [Finset.image_empty, hsign, mul_one, Module.Basis.coord_apply, grassmannScalarPart] using h

/-- The first-integration factor of the finite planar window has the
marked scalar as its based Taylor readout. The complete patch
mask is the same mask used for the positive-degree outer input. -/
theorem physicalT3_nativeUV_fastWindowTaylor_eq_markedScalar_of_discMass
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge)
    (W : Finset HexVertex) {n : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    {R : ℝ} (hR : 0 < R) (hSum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J) :
    let J := Finset.univ.image e
    let label (i : Fin (q+1)) : J := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let v := allWordCoordinateDirection (q+1)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u w => K.covariance.kernel z (s u - s w)
    let X (t : Fin (q+1) → ℂ) := ∑ x ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t) x
    let F := (gaussianCovarianceFunctional fast).toContinuousLinearMap
    let Z (t : Fin (q+1) → ℂ) := F (allWordPlanarWindowPolynomial D β ξ K.weights e W loc t)
    Summable (fun r => ‖allWordLabelledJet 0 (q+1) v (fun t =>
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1))‖) →
    Z 0 ≠ 0 ∧
    ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
        (fun t => Complex.log (Z t / Z 0)) 0 v =
      vacuumPlanarTaylorMultiplicity label *
        movingFirstStepMarkedWindowCoefficient Q K L M sites z ∅
          (coefficientRgSourceTupleMultiIndex label) (W.image firstTreePatchVertexEquiv) := by
  classical
  intro J label v fast X F Z hMass
  let N := (grassmannEvenPositiveSupports n).card + 1
  have hN t : X t^N = 0 := vacuumPlanarSpatial_outerInsertion_pow_eq_zero W loc
    (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t)
  have hX := allWord_outerInsertion_analyticAt D β ξ K.weights e W loc 0
  have hLog := allWord_scalarActivity_basedLog_of_summable F (siteGaussian_one fast) q X hX N hN hMass
  refine ⟨hLog.1, ?_⟩
  let C₀ r t := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1)
  let d := 0
  let p (j : Fin d) := -firstTreeWindowSite sites d j
  let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - p j)
  let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (p j - s u)
  let lift := firstStepGaussianLinearGeneratorMap B A
  let G := (externalCovarianceFunctional fast).comp
    (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp lift))).toLinearMap
  let ℓ r t := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries G (X t)) (r+1)
  let read := grassmannScalarPart d
  have hℓ r : AnalyticAt ℂ (ℓ r) 0 :=
    vacuumPlanarSpatial_logOrder_analyticAt G.toContinuousLinearMap hX (r+1)
  have hC r : C₀ r = read ∘ ℓ r := funext fun t =>
    (outerScalar_logOrder fast (LinearMap.id.comp lift) (X t) (r+1)).symm
  have hRead := vacuumPlanarSpatial_outerMarked_hasSum_coord_of_doubleSummable Q K z L M sites
    ∅ (W.image firstTreePatchVertexEquiv) d (Finset.empty_subset _) hR hSum
    (Nat.succ_ne_zero q) label
  apply ((hLog.2.mul_left (((q+1).factorial : ℂ)⁻¹)).unique (hRead.congr_fun ?_))
  intro r
  symm
  have hTop := allWordLabelledJet_top_eq_iteratedFDeriv 0 (q+1) v (C₀ r)
    (vacuumPlanarSpatial_logOrder_analyticAt F hX (r+1))
  change _ = ((q+1).factorial : ℂ)⁻¹ * AllWordLabelledJet.coeff (q+1) (fun _ => true)
    (allWordLabelledJet 0 (q+1) v (C₀ r))
  rw [hTop, hC r]
  let readC := read.toContinuousLinearMap
  have hDiff := readC.iteratedFDeriv_comp_left
    (show ContDiffAt ℂ (q+1 : ℕ∞ω) (ℓ r) 0 from (hℓ r).contDiffAt) (i := q+1) le_rfl
  have hv := DFunLike.congr_fun hDiff v
  change iteratedFDeriv ℂ (q+1) (read ∘ ℓ r) 0 v = read (iteratedFDeriv ℂ (q+1) (ℓ r) 0 v) at hv
  rw [hv, ← smul_eq_mul, ← map_smul]
  have hOrd := allWord_outerLog_labelled_eq_markedOuterOrder Q K z heven L M e sites W
    (d := d) loc s hsite r id
  change ((q+1).factorial : ℂ)⁻¹ • iteratedFDeriv ℂ (q+1) (ℓ r) 0 v =
    vacuumPlanarSpatial_markedOuterOrder Q K z L M sites W d label r at hOrd
  rw [hOrd]
  let H := ((initialEndpoint_exteriorBasis (X := FieldOccurrence)).coord ∅).comp
    (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)).toLinearMap
  have hH : H = read := LinearMap.ext (outerScalar_signedCoordinate sites d)
  rw [← hH]
  unfold vacuumPlanarSpatial_markedOuterOrder
  have hs := vacuumPlanarSpatial_markedOuterOrder_summable Q K z L M sites W d label r
  have h := (hs.hasSum.map H.toAddMonoidHom H.continuous_of_finiteDimensional).tsum_eq
  change (∑' a, H _) = H _ at h
  rw [← h]
  apply tsum_congr
  intro i
  let fits := ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (i v)).2.2 ⊆
    W.image firstTreePatchVertexEquiv
  let b := coefficientRgSourceTaylorReadout (fun (A : CoefficientRgFiniteSource J) =>
    ∏ v, movingFirstSourceCoefficient Q K.weights J A (i v)) label
  let Y := movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d) ⟨r,i⟩
  change (if fits then b * H Y else 0) = H (if fits then b • Y else 0)
  by_cases hf : fits
  · rw [ite_eq_left hf, ite_eq_left hf, map_smul, smul_eq_mul]
  · rw [ite_eq_right hf, ite_eq_right hf, map_zero]

/-- The actual finite first-integration scalars converge in each positive
labelled derivative to the ultraviolet readout of the moving bulk kernel.
The covariance and complete patch window are the same as in the finite
compensated correction. -/
theorem physicalT3_nativeUV_fastWindowTaylor_tendsto_of_discMass_and_markedNorm
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {q : ℕ} (e : Fin (q+1) → CoefficientRgEdge)
    (n : Finset HexVertex → ℕ) (loc : (W : Finset HexVertex) → HexVertex → Fin (n W))
    (s : (W : Finset HexVertex) → Fin (n W) → Pt)
    (hsite : ∀ W x, x ∈ W → s W (loc W x) = torusFirstStepModeCoordinates x.1)
    {R : ℝ} (hR : 0 < R) (hSum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites z) a c ρ < ⊤) :
    let J := Finset.univ.image e
    let label (i : Fin (q+1)) : J := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let v := allWordCoordinateDirection (q+1)
    let fast (W : Finset HexVertex) : Matrix (Fin (n W)) (Fin (n W)) ℂ :=
      fun u w => K.covariance.kernel z (s W u - s W w)
    let X (W : Finset HexVertex) (t : Fin (q+1) → ℂ) := ∑ x ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput (loc W) (physicalT3PlanarLabelledWindowAmplitude D β ξ K.weights e t) x
    let Z W t := gaussianCovarianceFunctional (fast W)
      (allWordPlanarWindowPolynomial D β ξ K.weights e W (loc W) t)
    (∀ᶠ W in atTop, Summable (fun r => ‖allWordLabelledJet 0 (q+1) v (fun t =>
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (gaussianCovarianceFunctional (fast W)) (X W t)) (r+1))‖)) →
    (∀ᶠ W in atTop, Z W 0 ≠ 0) ∧
    Tendsto (fun W => ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
      (fun t => Complex.log (Z W t / Z W 0)) 0 v) atTop
      (𝓝 (coefficientRgSourceTaylorReadout
        (coefficientRgFirstStepUltravioletSource (movingFirstStepBulkKernel Q K L M sites z) J) label)) := by
  classical
  intro J label v fast X Z hMass
  have hRead := hMass.mono (fun W hW =>
    physicalT3_nativeUV_fastWindowTaylor_eq_markedScalar_of_discMass Q K z heven L M sites
      e W (loc W) (s W) (hsite W) hR hSum hW)
  refine ⟨hRead.mono (fun _ h => h.1), ?_⟩
  have hLimit := physicalT3_nativeUV_outerTaylor_tendsto_of_doubleSummable_and_markedNorm
    Q K L M sites z a c ρ hρ hR hSum hMarked label
  exact (hLimit.comp (tendsto_finset_image_atTop_atTop
    firstTreePatchVertexEquiv.apply_symm_apply)).congr' (hRead.mono (fun _ h => h.2.symm))

end TiltedIsing.Impl.RG.Packet3
