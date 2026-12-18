-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePricePhysical
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLocalCorrection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusCovarianceCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceUniformRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped InnerProductSpace

/-- The sampled spectral mass, planar stencil, and weighted rows on the same physical frame. -/
@[expose] def UVSectionS8ShortCovarianceCapsAt
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b : ℝ} {P : VacuumPacketOneMember W support s b}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β)
    (a M η : ℝ) : Prop :=
  let O := P.O d.i d.y
  let m := physicalTorusUVNativeFastSymbol (sourceFastSetup d.frame.family d.frame.member) O 0
  let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice d.T) ℂ
  let point := torusFirstStepActualModeMomentum d.G.twist
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis)
  let row x := ‖physicalVacuumNativeLatticeRow d.frame.family d.frame.member O 0 x‖
  ((N : ℝ)⁻¹ * ∑ χ : χs, ‖m (point χ)‖) ≤ M ∧
  ((N : ℝ)⁻¹ * ∑ χ : χs, ‖kasteleynSymbol d.i.val (point χ) * m (point χ) - 1‖) ≤ (η/4)^2 ∧
  (∀ α ≤ a, Summable (fun x => firstIntegrationSpatialWeight α x * row x) ∧
    (∑' x, firstIntegrationSpatialWeight α x * row x) ≤ M) ∧
  ∃ U V : HexCoord → MeasureTheory.Lp ℂ 2 fatPatternMomentumMeasure,
    (∀ x, ‖U x‖ ≤ η / 4) ∧ (∀ x, ‖V x‖ ≤ η / 4) ∧
    ∀ x z, (∑ j : Fin 3, rgBerezinLiquidEdgeWeight d.i.val j * d.G.twist j *
      physicalVacuumNativeSiteImage d.frame O 0 (x + honeycombOffset j) z 0) =
      (if x = z then 1 else 0) + ⟪U x,V z⟫_ℂ

/-- One scale cap supplies the planar stencil and the sampled covariance bounds on
the physical frame. The common size bound is fixed at the chosen scale before
the packing, weight, source, and torus are used. -/
theorem uvSectionS8Short_covarianceCaps_of_supportBound
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo η : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) :
    ∃ cap a : ℝ, 0 < cap ∧ 0 < a ∧ ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ M : ℝ, 0 < M ∧
      ∀ {b : ℝ} (P : VacuumPacketOneMember W support s b), P.C = C →
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (d : UVSectionS8PhysicalDatum F P β),
        rgTorusShapeNorm d.T ≤ H → lo ≤ (d.T.scale : ℝ) * (s.val / 2) →
        d.G.twist 0 = 1 → ‖d.G.twist 1‖ = 1 → ‖d.G.twist 2‖ = 1 →
        UVSectionS8ShortCovarianceCapsAt d (min C.rowExponent (a * Real.sqrt s.val)) M η := by
  obtain ⟨seam, hseam, hSeam⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨cp, hcp, hPlane⟩ := physicalVacuumPlanarStencil_selectCap_of_supportBound hSupport hη hseam
  obtain ⟨ct, hct, hTorus⟩ := physicalVacuumTorusStencil_selectCap_of_supportBound hSupport hH hlo hη
  obtain ⟨cw, a, hcw, ha, hRows⟩ := uvSectionS8Short_uniformNativeWeightedRows_of_supportBound support hSupport
  refine ⟨min cp (min ct cw), a, lt_min hcp (lt_min hct hcw), ha, ?_⟩
  intro C s hs
  obtain ⟨Mt, hMt, hTorus⟩ := hTorus C s (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Mr, _, hRows⟩ := hRows C s (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max Mt Mr, hMt.trans_le (le_max_left _ _), ?_⟩
  intro b P hC F β d hShape hLo hy₀ hy₁ hy₂
  unfold UVSectionS8ShortCovarianceCapsAt
  intro O m χs point N row
  have hChart : d.frame.family.source.chart = kasteleynFamilyChart d.i.val := by
    rw [d.hFrameFamily]
    rfl
  have hMu : (sourceFastSetup d.frame.family d.frame.member).mu = kasteleynSymbol d.i.val := by
    rw [uvSection_shortReceiver_setup_eq d]
    exact funext (kasteleynBareDispersion_plane d.i.val)
  have hSupport' : firstStepFamilyMovingSupportConstant d.frame.family.source ≤ support := by
    rw [d.hFrameFamily]
    exact (P.support_eq d.i).le
  have hScale : d.frame.family.s₀ = s := by
    rw [d.hFrameFamily]
    rfl
  have hO := uvSectionLongNativeFrameChart_of_binding P d.i d.G O d.y d.frame
    d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hTransport (A B : DressedDispersionSourceFastFamily) (h : A = B)
      (u : DressedSourceParameter A.s₀.val A.bStar) (v : DressedSourceParameter B.s₀.val B.bStar)
      (hv : Eq.mp (congrArg (fun f : DressedDispersionSourceFastFamily =>
        DressedSourceParameter f.s₀.val f.bStar) h) u = v)
      (K : FirstStepFamilyData (DressedSourceParameter B.s₀.val B.bStar) C)
      (hK : ∀ x, K.covariance.kernel v x = dressedSourceFastSpatialMatrixElement B v x) :
      ∃ K : FirstStepFamilyData (DressedSourceParameter A.s₀.val A.bStar) C,
        ∀ x, K.covariance.kernel u x = dressedSourceFastSpatialMatrixElement A u x := by
    subst B
    subst v
    exact ⟨K, hK⟩
  obtain ⟨K, hK⟩ := hTransport d.frame.family (P.fast d.i) d.hFrameFamily d.frame.member
    d.y d.hFrameMember (hC ▸ P.K d.i) (by cases hC; exact P.covariance_eq d.i d.y)
  have hSpec := hTorus d.G d.frame O d.i.val K hChart hMu hSupport' hScale hO hK hShape hLo 0
  have hWeighted := hRows d.i.val d.frame.family d.frame.member O K hChart hSupport' hScale hO hK 0
  refine ⟨hSpec.1.trans (le_max_left _ _), hSpec.2, ?_, ?_⟩
  · intro α hα
    have hle (x : HexCoord) := mul_le_mul_of_nonneg_right
      (firstIntegrationSpatialWeight_mono hα x) (norm_nonneg (physicalVacuumNativeLatticeRow
        d.frame.family d.frame.member O 0 x))
    have hsα := hWeighted.1.of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
    exact ⟨hsα, (hsα.tsum_le_tsum hle hWeighted.1).trans (hWeighted.2.trans (le_max_right _ _))⟩
  · have hBand : max ‖liquidRootPlus d.i.val‖ ‖liquidRootMinus d.i.val‖ + seam ≤ Real.pi := by
      have h := hSeam d.i.val d.i.property
      unfold firstIntegrationBoundaryScale at h
      rw [(firstIntegration_liquidRoot_norm d.i.val).1, (firstIntegration_liquidRoot_norm d.i.val).2,
        max_self]
      linarith only [h, hseam]
    exact hPlane s (hs.trans (min_le_left _ _)) d.G.twist d.frame O d.i.val
      hChart hMu hSupport' hScale hO hBand hy₀ hy₁ hy₂ 0

end TiltedIsing.Impl.RG.Packet3
