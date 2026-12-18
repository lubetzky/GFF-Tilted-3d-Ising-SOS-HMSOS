-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepFourierConvolution
public import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import Mathlib.Tactic

/-! # Reproducing slow contractions by external cutoff convolution

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. This uses the actual lattice kernels,
not a multiplier equality substituted for an infinite contraction.
-/

@[expose] public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Absolute summability of the actual ordinary external kernel. -/
theorem firstBulkExternalKernel_summable (w : LiquidHoneycombWeights)
    (ζ : FirstParametersProfile) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    Summable (fun z => ‖firstIntegrationExternalKernel w ζ.toFun r 0 z‖) := by
  obtain ⟨C,b,hC,hb,hbound⟩ := firstIntegrationExternalKernel_bounds w ζ.gevrey ζ.support
  have h := (hbound r hr hr₁ 0 0 (by positivity)).2.1
  simpa [firstIntegrationSpatialWeight] using h

/-- Both external chart symbols are continuous; in particular the
periodized Fourier series has no distributional boundary contribution. -/
theorem firstBulkExternalSymbol_continuous (w : LiquidHoneycombWeights)
    (ζ : FirstParametersProfile) (r : ℝ) (hr : 0 < r) :
    Continuous (firstIntegrationExternalCutoffSymbol w ζ.toFun r) := by
  have hc : HasCompactSupport ζ.toFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support
  have hp := (firstIntegrationExternalChart_regular w ζ.gevrey.1 hc r hr
    (liquidRootPlus w) 0).1
  have hm := (firstIntegrationExternalChart_regular w ζ.gevrey.1 hc r hr
    (liquidRootMinus w) 0).1
  have hζ := ζ.gevrey.1.continuous
  unfold firstIntegrationExternalCutoffSymbol firstIntegrationRescaledSymbol
  fun_prop

/-- Fourier reconstruction of the actual external kernel whenever its
charts are contained in the Brillouin square. -/
theorem firstBulkExternalKernel_fourier (w : LiquidHoneycombWeights)
    (ζ : FirstParametersProfile) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hz : ∀ q : Fin 2 → ℝ, (∃ i, 1/2 ≤ |q i|) →
      infraredUnitChart (firstIntegrationExternalCutoffSymbol w ζ.toFun r) q = 0)
    (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
    HasSum (fun z => firstIntegrationExternalKernel w ζ.toFun r 0 z *
      firstBulkCharacter p (-z))
      (firstIntegrationExternalCutoffSymbol w ζ.toFun r p) := by
  have he (z : ℤ × ℤ) : firstIntegrationExternalKernel w ζ.toFun r 0 z =
      shellInverseFourierInterpolation (firstIntegrationExternalCutoffSymbol w ζ.toFun r)
        (z.1,z.2) := by
    simp [firstIntegrationExternalKernel]
  have hsum := firstBulkExternalKernel_summable w ζ r hr hr₁
  have hs : Summable (fun z => firstIntegrationExternalKernel w ζ.toFun r 0 z *
      firstBulkCharacter p (-z)) := by
    apply Summable.of_norm
    simpa only [norm_mul,firstBulkCharacter_norm,mul_one] using hsum
  suffices hh : (∑' z, firstIntegrationExternalKernel w ζ.toFun r 0 z *
      firstBulkCharacter p (-z)) = firstIntegrationExternalCutoffSymbol w ζ.toFun r p by
    rw [← hh]
    exact hs.hasSum
  have hi := infraredSymbol_lattice_fourier _
    (firstBulkExternalSymbol_continuous w ζ r hr) hz
    (by simpa only [← he] using hsum.of_norm) p hp
  convert hi using 1
  congr 1
  ext z
  rw [he]
  congr 1
  unfold firstBulkCharacter momentumPairing
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

/-- One external convolution leaves the slow covariance unchanged. The
series is a genuine `HasSum`; no value of a divergent `tsum` is used. -/
theorem firstBulkExternalKernel_reproduces_slow (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hz : ∀ q : Fin 2 → ℝ, (∃ i, 1/2 ≤ |q i|) →
      infraredUnitChart
        (firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1)) q = 0)
    (x : ℤ × ℤ) :
    HasSum (fun z => firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z *
      firstIntegrationSlowKernel D (x-z)) (firstIntegrationSlowKernel D x) := by
  have hh := firstBulkFourier_convolution
    (firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0)
    (firstIntegrationSlowMultiplier D)
    (firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1))
    (firstBulkExternalKernel_summable D.weights ζ _ (mul_pos (by norm_num) D.d.2) hd)
    (firstBulkSlowMultiplier_integrable D) ?_ x
  · simpa only [firstBulkExternal_mul_slow D ζ hsep,firstIntegrationSlowKernel] using hh
  · filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet] with p hp
    apply firstBulkExternalKernel_fourier D.weights ζ _ (mul_pos (by norm_num) D.d.2) hd hz p
    exact ⟨abs_le.mpr hp.1,abs_le.mpr hp.2⟩

/-- The actual fast covariance plus the externally reconstructed slow
covariance recovers the original free Green kernel (the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem firstBulkFast_add_reconstructedSlow (D : FirstIntegrationCutoff)
    (ζ : FirstParametersProfile) (hd : 2*D.d.1 ≤ 1)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (hz : ∀ q : Fin 2 → ℝ, (∃ i, 1/2 ≤ |q i|) →
      infraredUnitChart
        (firstIntegrationExternalCutoffSymbol D.weights ζ.toFun (2*D.d.1)) q = 0)
    (x : ℤ × ℤ) :
    firstIntegrationFastKernel D x +
      (∑' z, firstIntegrationExternalKernel D.weights ζ.toFun (2*D.d.1) 0 z *
        firstIntegrationSlowKernel D (x-z)) = freeGreenKernel D.weights x := by
  rw [(firstBulkExternalKernel_reproduces_slow D ζ hd hsep hz x).tsum_eq]
  exact firstIntegration_kernel_split D x

end TiltedIsing.Impl.RG
