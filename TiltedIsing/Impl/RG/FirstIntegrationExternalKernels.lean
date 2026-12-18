-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalDecay
import Mathlib.Tactic

/-! # Combining the two Fermi charts for the external cutoff

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. These are the inverse transforms of the actual symbols
ζ_d and μζ_d, with both Fermi points included.
-/

public section
open Classical MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Ordinary external cutoff in both Fermi charts (Step 1 of the proof of Proposition 5.12 [`st:first-external`]). -/
@[expose] noncomputable def firstIntegrationExternalCutoffSymbol
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (k : ℝ × ℝ) : ℂ :=
  firstIntegrationRescaledSymbol ζ d 0 (liquidRootPlus w) k +
    firstIntegrationRescaledSymbol ζ d 0 (liquidRootMinus w) k

/-- Actual ordinary or interior-black external convolution kernel,
Step 1 of the proof of Proposition 5.12 [`st:first-external`]. The multiplier for the latter is μζ_d. -/
@[expose] noncomputable def firstIntegrationExternalKernel
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (j : Fin 2)
    (x : ℤ × ℤ) : ℂ :=
  shellInverseFourierInterpolation
    (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k)
    (x.1,x.2)

/-- Inverse Fourier interpolation is additive for continuous compactly
supported symbols, so both physical charts contribute to the same kernel. -/
theorem firstIntegrationInverse_add {f g : ℝ × ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (fun k => f k+g k) x =
      shellInverseFourierInterpolation f x+shellInverseFourierInterpolation g x := by
  have hphase : Continuous (fun k : ℝ × ℝ =>
      Complex.exp (Complex.I*(momentumPairing k x : ℂ))) := by fun_prop [momentumPairing]
  have hi (u : ℝ × ℝ → ℂ) (hu : Continuous u) (hc : HasCompactSupport u) :
      Integrable (fun k => u k*Complex.exp (Complex.I*(momentumPairing k x : ℂ)))
        (volume.prod volume) :=
    (hu.mul hphase).integrable_of_hasCompactSupport hc.mul_right
  unfold shellInverseFourierInterpolation
  simp_rw [add_mul]
  rw [integral_add (hi f hf hfc) (hi g hg hgc),smul_add]

/-- Actual chart symbols are continuous and compactly supported. -/
theorem firstIntegrationExternalChart_regular (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (d : ℝ) (hd : 0 < d) (p : ℝ × ℝ) (j : Fin 2) :
    Continuous (firstIntegrationExternalChartSymbol w ζ d p j) ∧
      HasCompactSupport (firstIntegrationExternalChartSymbol w ζ d p j) := by
  have hf : ContDiff ℝ ∞ (fun k : ℝ × ℝ => ζ (d⁻¹ • (k-p))) :=
    hζ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hfc : HasCompactSupport (fun k : ℝ × ℝ => ζ (d⁻¹ • (k-p))) := by
    have hh := (hc.comp_smul (inv_ne_zero hd.ne')).comp_homeomorph (Homeomorph.subRight p)
    exact hh
  constructor
  · change Continuous (fun k => (kasteleynSymbol w k)^(j : ℕ)*
      ((d : ℂ)^0*ζ (d⁻¹ • (k-p))))
    exact ((kasteleynSymbol_isGevreyTwo w).1.continuous.pow _).mul
      (continuous_const.mul hf.continuous)
  · change HasCompactSupport (fun k => (kasteleynSymbol w k)^(j : ℕ)*
      ((d : ℂ)^0*ζ (d⁻¹ • (k-p))))
    have hh : HasCompactSupport (fun k => (kasteleynSymbol w k)^(j : ℕ)*ζ (d⁻¹ • (k-p))) := by
      exact hfc.mul_left
    simpa only [pow_zero,one_mul] using hh

/-- Both Fermi-chart inverse transforms sum to the actual external kernel. -/
theorem firstIntegrationExternalKernel_eq_add (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (d : ℝ) (hd : 0 < d) (j : Fin 2) (x : ℤ × ℤ) :
    firstIntegrationExternalKernel w ζ d j x =
      shellInverseFourierInterpolation (firstIntegrationExternalChartSymbol w ζ d (liquidRootPlus w) j) (x.1,x.2)+
      shellInverseFourierInterpolation (firstIntegrationExternalChartSymbol w ζ d (liquidRootMinus w) j) (x.1,x.2) := by
  have he : (fun k => (kasteleynSymbol w k)^(j : ℕ)*firstIntegrationExternalCutoffSymbol w ζ d k) =
      fun k => firstIntegrationExternalChartSymbol w ζ d (liquidRootPlus w) j k+
        firstIntegrationExternalChartSymbol w ζ d (liquidRootMinus w) j k := by
    funext k
    exact mul_add _ _ _
  obtain ⟨hp,hpc⟩ := firstIntegrationExternalChart_regular w hζ hc d hd (liquidRootPlus w) j
  obtain ⟨hm,hmc⟩ := firstIntegrationExternalChart_regular w hζ hc d hd (liquidRootMinus w) j
  unfold firstIntegrationExternalKernel
  rw [he,firstIntegrationInverse_add hp hm hpc hmc]

/-- Weighted absolute summability and the correct `C` and `Cd` costs for
the actual two-chart convolution kernels. Constants precede the scale. -/
theorem firstIntegrationExternalKernel_bounds (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ c*Real.sqrt d/2 →
      (∀ x, ‖firstIntegrationExternalKernel w ζ d j x‖ ≤ C*d^((j : ℕ)+2)*
        Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖firstIntegrationExternalKernel w ζ d j x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ d j) ≤ C*d^(j : ℕ) := by
  obtain ⟨C,c,hC,hc,hb⟩ := firstIntegrationExternalChart_bounds w hζ hs
  have hcompact : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro d hd hd₁ j a ha
  obtain ⟨hp,hps,hpt⟩ := hb d hd hd₁ (liquidRootPlus w)
    (kasteleynSymbol_liquidRootPlus_zero w) j a ha
  obtain ⟨hm,hms,hmt⟩ := hb d hd hd₁ (liquidRootMinus w)
    (kasteleynSymbol_liquidRootMinus_zero w) j a ha
  let kp : ℤ × ℤ → ℂ := fun x => shellInverseFourierInterpolation
    (firstIntegrationExternalChartSymbol w ζ d (liquidRootPlus w) j) (x.1,x.2)
  let km : ℤ × ℤ → ℂ := fun x => shellInverseFourierInterpolation
    (firstIntegrationExternalChartSymbol w ζ d (liquidRootMinus w) j) (x.1,x.2)
  have he (x : ℤ × ℤ) : firstIntegrationExternalKernel w ζ d j x = kp x+km x :=
    firstIntegrationExternalKernel_eq_add w hζ.1 hcompact d hd j x
  have hdom (x : ℤ × ℤ) :
      firstIntegrationSpatialWeight a x*‖firstIntegrationExternalKernel w ζ d j x‖ ≤
        firstIntegrationSpatialWeight a x*‖kp x‖+firstIntegrationSpatialWeight a x*‖km x‖ := by
    rw [he,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
  have hsum := (hps.add hms).of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hdom
  refine ⟨?_,hsum,?_⟩
  · intro x
    calc
      _ ≤ ‖kp x‖+‖km x‖ := by rw [he]; exact norm_add_le _ _
      _ ≤ _ := by have h₁ := hp x; have h₂ := hm x; change ‖kp x‖ ≤ _ at h₁; change ‖km x‖ ≤ _ at h₂; linarith
  · calc
      _ ≤ ∑' x, (firstIntegrationSpatialWeight a x*‖kp x‖+firstIntegrationSpatialWeight a x*‖km x‖) :=
        hsum.tsum_le_tsum hdom (hps.add hms)
      _ = firstIntegrationExternalWeightedL1 a kp+firstIntegrationExternalWeightedL1 a km :=
        hps.tsum_add hms
      _ ≤ _ := by change firstIntegrationExternalWeightedL1 a kp ≤ _ at hpt; change firstIntegrationExternalWeightedL1 a km ≤ _ at hmt; linarith

end TiltedIsing.Impl.RG
