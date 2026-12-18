-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.InfraredCutoffReality
import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import TiltedIsing.Impl.RG.FirstParametersProfile
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import Mathlib.Tactic

/-! # Real moving first-step covariances

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The paired cutoff is even and the bare multiplier
is conjugated by momentum reflection. The associated real-space
covariance and the slow external convolution are real.
-/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Lozenge Dimers
open scoped ComplexConjugate

/-- The actual Kasteleyn fast covariance is real in position space. -/
theorem kasteleynMovingFastFamily_kernel_real
    (w : LiquidHoneycombWeights) (s : {s : ℝ // 0 < s}) (b : ℝ) (hb : 0 < b)
    (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w))
    (y : DressedSourceParameter s.val b) (x : ℤ × ℤ) :
    conj (dressedSourceFastSpatialMatrixElement (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) =
      dressedSourceFastSpatialMatrixElement (kasteleynMovingFastFamily w s b hb hs hbsmall) y x := by
  let F := kasteleynMovingFastFamily w s b hb hs hbsmall
  have hm (k : ℝ × ℝ) :
      movingFastCovarianceSymbol (sourceFastSetup F y) (-k) =
        conj (movingFastCovarianceSymbol (sourceFastSetup F y) k) := by
    have hcut : physicalDispersionCutoff (sourceFastSetup F y) (-k) =
        physicalDispersionCutoff (sourceFastSetup F y) k := F.physicalCutoff_even y k
    unfold movingFastCovarianceSymbol
    rw [hcut]
    have hμ : (sourceFastSetup F y).mu = kasteleynSymbol w :=
      kasteleynMovingFastFamily_mu w s b hb hs hbsmall y
    simp only [hμ, firstIntegration_symbol_conj]
    by_cases hz : kasteleynSymbol w k = 0
    · simp [hz]
    · have hz' : conj (kasteleynSymbol w k) ≠ 0 := by simpa using hz
      simp [hz, hz']
  have h := firstIntegrationNormalizedInverse_real hm x
  let yF : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar := y
  have he := firstStepFamilyMoving_normalizedInverse F yF x
  exact (congrArg conj he).trans (h.trans he.symm)

/-- The external cutoff used by the moving family has a real convolution
at the common support scale. -/
theorem movingFirstStepExternalKernel_real
    (w : LiquidHoneycombWeights) {d : ℝ} (hd : 0 < d) (hsmall : d < firstIntegrationBoundaryScale w)
    (x : ℤ × ℤ) :
    conj (normalizedFourierInverse (firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d) x) =
      normalizedFourierInverse (firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d) x := by
  have he := firstStepFamily_periodicExternal_fourier w firstParametersProfile.support hd hsmall
    (0 : Fin 2) x
  simp only [Fin.val_zero, pow_zero, one_mul] at he
  rw [← he]
  apply firstIntegrationExternalKernel_real
  intro q
  simp [firstParametersProfile, infraredExternalCutoffProfile_even]

end TiltedIsing.Impl.RG
