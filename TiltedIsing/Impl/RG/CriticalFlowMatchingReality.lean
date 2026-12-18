-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalWickStep
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCriticalInput
import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensationReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
import TiltedIsing.Impl.RG.InfraredCutoffReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import TiltedIsing.Impl.RG.CriticalFlowPhysicalShellReality
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Reality of the corrected interaction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Dimers Lozenge
open scoped ComplexConjugate ENNReal

local instance packetFourMatchingRealityOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem packetFour_fastSymbol_reflect
    (S : PhysicalDispersionSetup) (μ : (ℝ × ℝ) → ℂ) (hS : S.mu = μ)
    (hμ : ∀ q, μ (-q) = conj (μ q))
    (hχ : ∀ q, physicalDispersionCutoff S (-q) = physicalDispersionCutoff S q)
    (q : ℝ × ℝ) : movingFastCovarianceSymbol S (-q) = conj (movingFastCovarianceSymbol S q) := by
  simp only [movingFastCovarianceSymbol, hS, hχ, hμ]
  by_cases hz : μ q = 0
  · simp [hz]
  · have hz' : conj (μ q) ≠ 0 := by simpa using hz
    simp [hz, hz', map_div₀]

/-- The compensated first step is real on both moving flavors, using
the signed first-step covariance on the supplied member. The extra
cutoff integration has the same reflection (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem physicalPacketFour_correctedEndpoint_physicalReal
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x})
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤) :
    (physicalNativeUVBulkKernel (P.O i y) (physicalT2OuterInput Q P i y sites a c hMarked)).PhysicalReal := by
  let O := P.O i y
  let V := physicalT2OuterInput Q P i y sites a c hMarked
  have hCov (x : HexCoord) : conj ((P.K i).covariance.kernel y x) = (P.K i).covariance.kernel y x := by
    rw [P.covariance_eq i y x]
    let F := P.fast i
    have hμ : (sourceFastSetup F y).mu = kasteleynSymbol i.val :=
      kasteleynMovingFastFamilyOf_mu i.val (P.Wt i) s b P.hb (P.hs i) (P.hbScale i) y
    have hSym := packetFour_fastSymbol_reflect (sourceFastSetup F y) (kasteleynSymbol i.val) hμ
      (firstIntegration_symbol_conj i.val) (F.physicalCutoff_even y)
    have he := firstStepFamilyMoving_normalizedInverse F y x
    exact (congrArg conj he).trans ((firstIntegrationNormalizedInverse_real hSym x).trans he.symm)
  have hExt (x : HexCoord) : conj ((P.K i).externalKernel y x) = (P.K i).externalKernel y x := by
    rw [(P.K i).external_fourier, funext (P.external_eq i y)]
    apply movingFirstStepExternalKernel_real i.val (by positivity [P.C.scale_pos])
    rw [P.scale_eq]
    exact P.small i
  have hK : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) a c ≠ ⊤ := by
    rw [firstBulkSourceMarkedNorm_zero] at hMarked
    simpa only [movingFirstStepBulkKernel_zero_index] using hMarked.ne
  let U := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hK
  have hU : U.toJetKernel.PhysicalReal :=
    movingFirstStep_physicalReal_of_signedCoefficients U _ (fun _ _ _ => rfl)
      (movingFirstStepSignedKernel_real_of_kernels Q (P.K i) y hCov hExt
        P.packingSize (P.packing i) 1 sites) O.opposite_zeros
  let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  have hJ : J.PhysicalReal := JetKernel.localize_physicalReal _ _ _ (coefficientRgCompensatingJet_real _)
  have hV : V.PhysicalReal := by
    intro n α x
    change (U.toJetKernel.add J).value n (criticalJetLegExchange ∘ α) x =
      conj ((U.toJetKernel.add J).value n α x)
    simp only [JetKernel.add, hU n α x, hJ n α x, map_add]
  have hCut (q : ℝ × ℝ) :
      nativeAdaptedInfraredCutoff (movingNativeChart O) 0 (-q) =
        nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q := by
    change adaptedInfraredCutoff (physicalNativeShellChart (movingNativeChart O)) 0 (-q) =
      adaptedInfraredCutoff (physicalNativeShellChart (movingNativeChart O)) 0 q
    exact adaptedInfraredCutoff_even _ _ q
  have hReflect (w : Fin 2) (q : ℝ × ℝ) :
      movingNativeCorrectionSymbol O (criticalFermiExchange w) (-q) =
        conj (movingNativeCorrectionSymbol O w q) := by
    simp only [movingNativeCorrectionSymbol, movingNativeCorrectionNumerator,
      adaptedInfraredCutoff_even, hCut, criticalLocalDispersion_reflect, map_div₀, Complex.conj_ofReal]
  change (sourceRGGaussianStep O (fun _ => movingNativeCorrectionSymbol O) 0 V).PhysicalReal
  exact sourceRGGaussianStep_physicalReal_of_reflect O 0 _ hReflect V hV

end TiltedIsing.Impl.RG.Packet3
