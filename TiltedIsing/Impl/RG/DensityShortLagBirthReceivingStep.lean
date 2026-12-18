-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthCenteredPlane
public import TiltedIsing.Impl.RG.DensityShortLagBirthCenteredSign
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Match the next prepared marginal to the centered native birth words,
using the actual marginals and the signed untrimmed comparison at this shell. -/
theorem shortLag_birthReceivingCarry_succ_of_matchedMarginals
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℂ) (i : Fin 2) (e : Fin 3) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (N J K : JetKernel (physicalNativeShellChart A).shell.p) {κ ρ r C : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r) (hC : 1 ≤ C) (hDegree : C ^ 2 ≤ ρ) :
    let D := physicalNativeShellChart A
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let j := t+n
    let X := B.withTranslatedDiagonalBirth t e i
    let L := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
    let U := nativePositionPlaneBirthTrack D g w t seed n
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let L' := (nativePositionPlaneBirthLabels (decide (w = 1)) t (n+1)).2
    let U' := nativePositionPlaneBirthTrack D g w t seed (n+1)
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    let ζ := 1 + (X.history (j+1)).2
    ζ = nativeDivisor D g (j+1) →
    planeSlotConst D * (2 * infraredScale D.shell j) ≤ C * (r/2) →
    PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c N →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) →
    (∀ l k, (dirs l k).length ≤ 2) → nativeJetPlaneFamilyMass deg κ ρ r r dirs M < ⊤ →
    PlaneRowsNeutral D L' U' → J.ReferenceFlavorNeutral → K.ReferenceFlavorNeutral →
    (∀ (v : Fin 2) (q : Fin 2 → ℝ × ℝ),
      (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
      jetQuasiMomentum (jetQuadraticLabels v) q = 0 →
      J.symbol 1 (jetQuadraticLabels v) q =
        K.symbol 1 (jetQuadraticLabels v) q - K.symbol 1 (jetQuadraticLabels v) 0) →
    (∀ f a x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] f a x)
      (J.value f a x)) →
    (∀ f a x, HasSum (fun t : Pt => sourceRGRawNormalize ζ
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) f a x)
      (K.value f a x)) →
    (∀ k (α : Fin (2*k+2) → Fin 4) (q : Fin (2*k+2) → ℝ × ℝ),
      K.symbol (2*k+1) α q = ((N.smul (-1)).normalize ζ).symbol (2*k+1) α q) →
    PlaneLeafSymbolInv D (L'.degree 1) (L'.colors 1) (L'.directions 1)
      (fun l => markedPush (nativePositionMarkedUntrimmedDegree L')
        (nativePositionMarkedUntrimmedRows L' D g (j+1) U') (.inl l)) (j+1) c (J.smul (-1)) := by
  intro D w j X L U deg col dirs M L' U' c ζ hζ hPrice hN hNeutral hDirs hMass hNext hJN hKN
    hDiag hJM hKM hRaw
  have hc (f : ℕ) : c f ≠ 0 := by
    have hs := packet7C3PositionScale_pos D
    have hσ : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (pow_pos hs _) (pow_pos (div_pos (Real.sqrt_pos.mpr hσ) hs) _)).ne'
  have hJN' : (J.smul (-1)).ReferenceFlavorNeutral := by
    intro f a x ha
    change (-1 : ℂ) * J.value f a x = 0
    rw [hJN f a x ha, mul_zero]
  refine shortLag_birthReceivingCarry_succ_of_centeredSymbol D g w t n seed N (J.smul (-1))
    hκ hρ hr hC hPrice hDegree hN hNeutral hDirs hMass hc hNext hJN' ?_
  intro d β p hp hcons
  have hCenter := shortLag_receivingSymbol_centered_of_marginals X j e J K hJN hKN hDiag hJM hKM d β p
    (fun l => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D (j+1) _ (hp l)).le) hcons
  exact hζ ▸ shortLag_signedReceivingSymbol_of_centered J K N ζ hRaw d β p hCenter

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
