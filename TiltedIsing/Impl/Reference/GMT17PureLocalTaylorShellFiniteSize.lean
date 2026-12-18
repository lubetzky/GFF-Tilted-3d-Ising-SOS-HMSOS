-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetCovariance
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison

/-! # Finite-size bound for the jet lines

The common stretched-exponential moment bound controls the difference
between a shell's antiperiodic image sum and its planar kernel on the
half-period box. The estimate uses the scale-one volume `L / 2^k`.
-/

public section

open scoped ContDiff
open Filter

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Uniform image defect in scale-one units, before restoring the
engineering dimensions of the jet covariance. -/
theorem norm_taylorShellSymbol_sub_planar_le (hc : 0 < c0) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b L, 0 < L → ∀ x : ℝ × ℝ,
      |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a b) x -
        shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a b) x‖ ≤
        A * (32 / L^2 * (1 + 16 / L^2)) := by
  obtain ⟨C, d, hC, hd, hdec⟩ := P.taylorShellSymbol_uniform_decay c0 hc
  let A := C * (16 : ℕ).factorial * d⁻¹ ^ 16 * Real.exp d
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro z hz w a b L hL x hx₁ hx₂
  let m := P.taylorShellSymbol c0 z w a b
  have hm := P.taylorShellSymbol_contDiff c0 hc hz w a b
  have hs := P.taylorShellSymbol_eq_zero c0 hc z w a b
  rw [torusProbeKernel, irModeSum_eq_image hc m hm hs hL]
  apply norm_imageSeries_sub_le (show 0 ≤ A by dsimp [A]; positivity) _ hL x hx₁ hx₂
  intro y
  rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (planar_moment_le_of_decay hC.le hd (hdec z hz w a b) y)
  have h₁ : (1 : ℝ) ≤ 1 + |y.1| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : (1 : ℝ) ≤ 1 + |y.2| := le_add_of_nonneg_right (abs_nonneg _)
  gcongr <;> norm_num

/-- Every scale-one jet line converges at fixed ratio when the square
torus grows, even along a converging displacement. -/
theorem tendsto_taylorShellSymbol_atTop (hc : 0 < c0) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (w : ℤˣ) (a b : TaylorJetOrder) {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : Tendsto x atTop (nhds x₀)) :
    Tendsto (fun L => torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a b) (x L))
      atTop (nhds (shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a b) x₀)) :=
  tendsto_torusProbeKernel_atTop c0 hc _ (P.taylorShellSymbol_contDiff c0 hc hz w a b)
    (P.taylorShellSymbol_eq_zero c0 hc z w a b) hx

/-- The dimensionless jet covariance is the scale-one image sum on the
torus with volume parameter `L / 2^k`. -/
theorem normalizedTaylorJetCov_eq_scaleOne {L : ℝ} (hc : 0 < c0) (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) (a b : TaylorJetSite N) :
    P.normalizedTaylorJetCov c0 L N k z (taylorJetEquiv N a) (taylorJetEquiv N b) =
      if a.1.2 = b.1.2 then torusProbeKernel c0 (L / 2^k)
        (P.taylorShellSymbol c0 z a.1.2 a.2 b.2)
        (((2 : ℝ)^k)⁻¹ • (samplePoint L N b.1.1 - samplePoint L N a.1.1)) else 0 := by
  rw [P.normalizedTaylorJetCov_eq_position c0 hL.ne' hN k z]
  split_ifs
  · rw [torusProbeKernel_scale c0 hc hL k _
      (P.taylorShellSymbol_eq_zero c0 hc z a.1.2 a.2 b.2), ← mul_assoc,
      ← Complex.ofReal_mul]
    have h : (2 : ℝ)^k ≠ 0 := by positivity
    rw [← mul_pow, mul_inv_cancel₀ h, one_pow, Complex.ofReal_one, one_mul]
  · rfl

/-- Above the dyadic size threshold the normalized jet line differs from
its planar counterpart by an inverse-square error in the rescaled size. -/
theorem norm_normalizedTaylorJetCov_sub_planar_le_of_dyadic_volume (hc : 0 < c0) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ∀ (k : ℕ) {L M : ℝ}, 1 ≤ M → M * 2^k ≤ L →
        ∀ {N : ℕ}, 0 < N → ∀ a b : TaylorJetSite N,
        let x := ((2 : ℝ)^k)⁻¹ • (samplePoint L N b.1.1 - samplePoint L N a.1.1)
        |x.1| ≤ (L / 2^k) / 2 → |x.2| ≤ (L / 2^k) / 2 →
        ‖P.normalizedTaylorJetCov c0 L N k z (taylorJetEquiv N a) (taylorJetEquiv N b) -
          (if a.1.2 = b.1.2 then
            shellInverseFourierInterpolation (P.taylorShellSymbol c0 z a.1.2 a.2 b.2) x else 0)‖ ≤
          A / M^2 := by
  obtain ⟨A, hA, hbound⟩ := P.norm_taylorShellSymbol_sub_planar_le c0 hc
  refine ⟨544 * A, by positivity, ?_⟩
  intro z hz k L M hM hLM N hN a b x hx₁ hx₂
  have hk : (0 : ℝ) < 2^k := by positivity
  have hM' : M ≤ L / 2^k := (le_div_iff₀ hk).mpr hLM
  have hℓ : 0 < L / 2^k := zero_lt_one.trans_le (hM.trans hM')
  have hL : 0 < L := (div_pos_iff_of_pos_right hk).mp hℓ
  rw [P.normalizedTaylorJetCov_eq_scaleOne c0 hc hL hN k z]
  split_ifs
  · refine (hbound z hz a.1.2 a.2 b.2 (L / 2^k) hℓ x hx₁ hx₂).trans ?_
    have hs : M^2 ≤ (L / 2^k)^2 :=
      pow_le_pow_left₀ (zero_le_one.trans hM) hM' _
    have hs' : (1 : ℝ) ≤ (L / 2^k)^2 := (one_le_pow₀ hM).trans hs
    have ha : 32 / (L / 2^k)^2 ≤ 32 / M^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
    have hb : 1 + 16 / (L / 2^k)^2 ≤ 17 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) zero_lt_one hs'
      norm_num at h
      linarith
    calc
      _ ≤ A * (32 / M^2 * 17) := by gcongr
      _ = _ := by ring
  · simp only [sub_self, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT20Parameters
