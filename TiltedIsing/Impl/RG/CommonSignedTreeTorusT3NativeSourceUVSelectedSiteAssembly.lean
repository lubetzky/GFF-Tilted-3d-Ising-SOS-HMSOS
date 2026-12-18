-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedIdentification
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionSiteIdentification
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVWindowPermutation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import Mathlib.Tactic

/-! # Selected cutoff-zero source readout using the physical finite site windows -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Grassmann Lozenge Packet3 Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance uvSelectedSiteFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

noncomputable local instance uvSelectedSiteRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance uvSelectedSiteSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The selected UV Taylor coefficient is the limit of the compensated
bare site scalars. The same outer windows pay the finite-section BBF
rows and exhaust the selected endpoint, and all source permutations
refer to the original positions. -/
theorem uvSource_taylor_eq_bare_of_memberSites
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {E : Finset CoefficientRgEdge} {q : ℕ} (e : Fin (q+1) → E) (torus : RGTorusShape)
    (n : Finset HexVertex → ℕ) (loc : (W : Finset HexVertex) → HexVertex → Fin (n W))
    (site : (W : Finset HexVertex) → Fin (n W) → Pt)
    (hSite : ∀ W x, x ∈ W → site W (loc W x) = torusFirstStepModeCoordinates x.1)
    (B : SourceWord → Raw) {s A L : ℝ} (hA : 0 < A) (hL : 0 < L) (b : ℂ) :
    let K := T.packetOne.K T.weight
    let F₀ := T.packetOne.fast T.weight
    let P := sourceFastSetup F₀ T.parameter
    let Q := T.split
    let ℓ := T.packetOne.packingSize
    let M := T.packetOne.packing T.weight
    let gc := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
    let J := JetKernel.localize T.outer.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    let U : SourceWord → Raw := fun
      | [] => T.outerInput.value
      | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f,fs)
    let marked (W : Finset HexVertex) S m := movingFirstStepMarkedWindowCoefficient Q K ℓ M T.sites T.parameter S m
      (W.image firstTreePatchVertexEquiv)
    let outerWindow (W : Finset HexVertex) := vacuumPlanarSpatial_outerWindowRaw
      (fun S => vacuumPlanarOuterOrdinaryWindow Q K ℓ M T.sites T.parameter S (W.image firstTreePatchVertexEquiv))
      (marked W) J
    let marks : Fin (q+1) → CoefficientRgEdge := Subtype.val ∘ e
    let Z W (u : Fin (q+1) → CoefficientRgEdge) :=
      allWordPlanarWindowPolynomial (F.D.slice β) β (x,y) K.weights u W (loc W)
    let fast (W : Finset HexVertex) : Matrix (Fin (n W)) (Fin (n W)) ℂ :=
      fun i j => K.covariance.kernel T.parameter (site W i - site W j)
    let full (W : Finset HexVertex) : Matrix (Fin (n W)) (Fin (n W)) ℂ :=
      fun i j => physicalVacuumNativeLatticeRow F₀ T.parameter T.outer 0 (site W i - site W j)
    let read W (C : Matrix (Fin (n W)) (Fin (n W)) ℂ) :=
      ((q+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (q+1)
        (fun t => Complex.log (gaussianCovarianceFunctional C (Z W marks t) /
          gaussianCovarianceFunctional C (Z W marks 0))) 0 (allWordCoordinateDirection (q+1))
    ∀ (M₀ : ℝ), 0 ≤ M₀ → VacuumPlanarMemberInverseReserves P T.outer M₀ →
    ∀ (D₀ : ℝ≥0∞), D₀ ≠ ⊤ →
    (∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q ℓ M K T.parameter 1
          T.fieldWeight.val (firstTreeWindowSite T.sites f) i)
          (firstTreeWindowOutput T.sites f) T.spatialWeight.val root) ≤ D₀) →
    ∀ {R : ℝ}, 0 < R →
    (∀ J, MovingFirstStepSourceDoubleSummable Q K ℓ M T.sites T.parameter R J) →
    (∀ W, firstBulkSourceMarkedNorm (marked W) T.spatialWeight T.fieldWeight σ < ⊤) →
    AllWordPlanarEnvelopeAt gc B s A L →
    (∀ W w n a z, ‖outerWindow W w n a z‖ ≤ ‖B w n a z‖) →
    (∀ w n a z, ‖U w n a z‖ ≤ ‖B w n a z‖) →
    (∀ w n a z, Tendsto (fun W => outerWindow W w n a z) atTop (𝓝 (U w n a z))) →
    (∀ W V u, Summable (fun i =>
      ‖bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V (outerWindow W)) u i‖)) →
    (∀ᶠ W in atTop,
      gaussianCovarianceFunctional (fast W) (Z W marks 0) ≠ 0 ∧
      gaussianCovarianceFunctional (full W) (Z W marks 0) ≠ 0) →
    Tendsto (fun W => read W (full W)) atTop (𝓝 b) →
    Tendsto (fun W => read W (fast W)) atTop
      (𝓝 (coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E) e)) →
    coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e = b := by
  intro K F₀ P Q ℓ M gc J U marked outerWindow marks Z fast full read
    M₀ hM₀ hInv D₀ hD₀ hOrd R hR hSum hWindow hEnvelope hDom hU hExhaust hMass hNonzero hBare hFast
  apply T.uvSource_taylor_eq_bare_of_envelope_and_siteLimits σ hσ hMarked e torus
    outerWindow B hA hL (fun W => read W (full W)) (fun W => read W (fast W)) b
    hEnvelope hDom hU hExhaust hBare hFast
  intro τ
  filter_upwards [hNonzero] with W hW
  let eτ := marks ∘ τ
  have hChart := T.packetOne.chart T.weight T.parameter
  have hF : F₀.source.chart = kasteleynFamilyChart K.weights := by
    rw [T.packetOne.weight_eq T.weight]
    rfl
  have hSpace : firstStepFamilyMovingSupportConstant F₀.source * F₀.s₀.val ≤ T.packetOne.C.scale := by
    have hSupport : firstStepFamilyMovingSupportConstant F₀.source = T.support :=
      T.packetOne.support_eq T.weight
    rw [hSupport, show F₀.s₀ = T.scale from rfl,
      T.packetOne.scale_eq, T.packetOne.d_eq]
  have hBoundary : 2 * T.packetOne.C.scale < firstIntegrationBoundaryScale K.weights := by
    rw [T.packetOne.scale_eq, T.packetOne.weight_eq T.weight]
    exact T.packetOne.small T.weight
  have hSep : 6 * T.packetOne.C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖ := by
    rw [T.packetOne.scale_eq, T.packetOne.weight_eq T.weight]
    exact T.packetOne.sep T.weight
  have hProfile k : K.externalMultiplier T.parameter k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun
        (2 * T.packetOne.C.scale) k := by
    rw [T.packetOne.weight_eq T.weight]
    exact T.packetOne.external_eq T.weight T.parameter k
  have hEven := K.movingExternalKernel_even_of_profile T.parameter hBoundary hProfile
  have hLim := physicalT3_nativeUV_correctionSite_tendsto_of_subwordMass_and_memberReserves
    Q F₀ T.parameter T.outer hChart K hF hSpace hBoundary hSep hProfile
    (T.packetOne.covariance_eq T.weight T.parameter) hEven M₀ hM₀ hInv ℓ M T.sites
    W (loc W) (site W) (hSite W) T.spatialWeight T.fieldWeight D₀ hD₀ hOrd
    hR hSum σ hσ (hWindow W) eτ (fun V _ => hMass W V _)
  obtain ⟨hF₀, hF₁⟩ := physicalT3_nativeUV_windowTaylor_eq_of_permutation
    (F.D.slice β) β (x,y) K.weights marks τ W (loc W)
    (gaussianCovarianceFunctional (fast W)).toContinuousLinearMap hW.1
  obtain ⟨hB₀, hB₁⟩ := physicalT3_nativeUV_windowTaylor_eq_of_permutation
    (F.D.slice β) β (x,y) K.weights marks τ W (loc W)
    (gaussianCovarianceFunctional (full W)).toContinuousLinearMap hW.2
  let eval (C : Matrix (Fin (n W)) (Fin (n W)) ℂ) (u : Fin (q+1) → CoefficientRgEdge) :=
    iteratedFDeriv ℂ (q+1)
      (fun t => Complex.log (gaussianCovarianceFunctional C (Z W u t) /
        gaussianCovarianceFunctional C (Z W u 0))) 0 (allWordCoordinateDirection (q+1))
  have hFastEval : eval (fast W) eτ = eval (fast W) marks := hF₁
  have hFullEval : eval (full W) eτ = eval (full W) marks := hB₁
  have h := hLim hF₀ hB₀
  change Tendsto _ atTop (𝓝
    (((q+1).factorial : ℂ)⁻¹ * eval (full W) eτ -
      ((q+1).factorial : ℂ)⁻¹ * eval (fast W) eτ)) at h
  rw [hFastEval, hFullEval] at h
  exact h

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
