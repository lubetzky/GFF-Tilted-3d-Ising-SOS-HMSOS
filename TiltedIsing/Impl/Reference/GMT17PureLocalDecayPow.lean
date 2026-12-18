-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellDecay
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-!
# Decay of every order of the first-shell position propagator, in the circle distance

For the infinite-volume limit of the rooted readout sums (clause (i) of the construction lemma
 at the first step) the integrand over the `r` free vertices must be dominated by
`(1+‖y‖)^{-p}` with `p > 2r`, uniformly in the volume. This file proves the needed decay of the
first-shell propagator: the planar propagator `Ĝ` (inverse Fourier transform of a smooth compactly
supported multiplier) decays faster than any power (iterated integration by parts, as in
`planar_decay_of_contDiff`), and the finite-torus propagator, which is its antiperiodic image sum
(`positionPropagator_zero_eq_image`), decays in the circle distance:
`|G_L(x)| (1 + cd_L(x₁))^q (1 + cd_L(x₂))^q ≤ K_q` for all `L ≥ 1` (the image argument of
GMT20 App. B, A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1904.07526, eq. (B.9)).

## Statement

* `planar_decay_pow_of_contDiff` (PROVEN): `‖Ĝ_m(y)‖ (1+|y₁|)^q (1+|y₂|)^q ≤ C_q`.
* `imageRow_le_four` (PROVEN): `Σ_k (1+|y-Lk|)^{-2} ≤ 4` for `L ≥ 1`.
* `circDist_sub_int_mul`, `circDist_eq_abs` (PROVEN): periodicity; `cd_L(s) = |s|` for `|s| ≤ L/2`.
* `norm_positionPropagator_zero_le_pow` (PROVEN, premise `0 < c₀`): for every `q` one `K ≥ 0` with
 `‖G_L^ω(x)‖ (1 + cd_L(x₁))^q (1 + cd_L(x₂))^q ≤ K` for all `L ≥ 1`, `ω`, `x`.
* `continuous_planarShell` (PROVEN): the planar first-shell propagator is continuous.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem one_add_pow_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (1 + a) ^ q * (1 + b) ^ q ≤ 4 ^ q * (1 + a ^ (2 * q) + b ^ (2 * q)) := by
  set M := max a b
  have hM : 0 ≤ M := le_trans ha (le_max_left _ _)
  have h1 : (1 + a) * (1 + b) ≤ (1 + M) ^ 2 := by
    have := le_max_left a b
    have := le_max_right a b
    nlinarith
  have h2 : 1 + M ≤ 2 * max 1 M := by
    have := le_max_left 1 M
    have := le_max_right 1 M
    linarith
  have h3 : max 1 M ^ (2 * q) ≤ 1 + a ^ (2 * q) + b ^ (2 * q) := by
    have ha' : 0 ≤ a ^ (2 * q) := by positivity
    have hb' : 0 ≤ b ^ (2 * q) := by positivity
    rcases max_choice 1 M with h | h <;> rw [h]
    · simp; linarith
    · rcases max_choice a b with h' | h' <;> simp only [M, h'] <;> linarith
  calc (1 + a) ^ q * (1 + b) ^ q = ((1 + a) * (1 + b)) ^ q := (mul_pow _ _ _).symm
    _ ≤ ((1 + M) ^ 2) ^ q := pow_le_pow_left₀ (by positivity) h1 q
    _ ≤ ((2 * max 1 M) ^ 2) ^ q := by gcongr
    _ = 4 ^ q * max 1 M ^ (2 * q) := by
      rw [mul_pow, pow_mul (max 1 M) 2 q, mul_pow]; norm_num
    _ ≤ 4 ^ q * (1 + a ^ (2 * q) + b ^ (2 * q)) := by gcongr

/-- **Decay of every order of a planar propagator** (PROVEN): the inverse Fourier interpolation
of a smooth, compactly supported multiplier decays like `(1+|y₁|)^{-q}(1+|y₂|)^{-q}`. -/
theorem planar_decay_pow_of_contDiff {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hcs : HasCompactSupport m) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation m y‖ * ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q) ≤ C := by
  have hderiv : ∀ k : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ k m q‖)
      (volume : Measure (ℝ × ℝ)) := fun k =>
    ((hm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
      (hcs.iteratedFDeriv k).norm
  set F := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ m
  have hb (n : ℕ) (v : ℝ × ℝ) : ∃ B : ℝ, ∀ w' : ℝ × ℝ,
      |(momentumPairingCLM v) w'| ^ n * ‖F w'‖ ≤ B := by
    refine ⟨‖v‖ ^ n * (2 * Real.pi * ‖momentumPairingCLM‖) ^ 0 * (2 * 0 + 2) ^ n *
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
          ∫ q : ℝ × ℝ, ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖ ∂(volume : Measure (ℝ × ℝ)),
      fun w' => ?_⟩
    have h := fourierIteratedIntegrationByPartsBound m n hm hderiv v w'
    rwa [norm_iteratedFDeriv_zero] at h
  obtain ⟨B0, hB0⟩ := hb 0 (1, 0)
  obtain ⟨B1, hB1⟩ := hb (2 * q) (1, 0)
  obtain ⟨B2, hB2⟩ := hb (2 * q) (0, 1)
  have hB0' : 0 ≤ B0 := le_trans (by positivity) (hB0 0)
  have hB1' : 0 ≤ B1 := le_trans (by positivity) (hB1 0)
  have hB2' : 0 ≤ B2 := le_trans (by positivity) (hB2 0)
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * (4 ^ q * (B0 + (2 * Real.pi) ^ (2 * q) * (B1 + B2))),
    by positivity, fun y => ?_⟩
  set w' : ℝ × ℝ := (-y.1 / (2 * Real.pi), -y.2 / (2 * Real.pi))
  have hG : ‖shellInverseFourierInterpolation m y‖ = ((2 * Real.pi) ^ 2)⁻¹ * ‖F w'‖ := by
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have h1 : |y.1| = 2 * Real.pi * |w'.1| := by
    simp only [w', abs_div, abs_neg, abs_of_pos hpi]; field_simp
  have h2 : |y.2| = 2 * Real.pi * |w'.2| := by
    simp only [w', abs_div, abs_neg, abs_of_pos hpi]; field_simp
  have e1 : |(momentumPairingCLM (1, 0)) w'| = |w'.1| := by
    rw [momentumPairingCLM_apply]; simp [momentumPairing]
  have e2 : |(momentumPairingCLM (0, 1)) w'| = |w'.2| := by
    rw [momentumPairingCLM_apply]; simp [momentumPairing]
  have k0 := hB0 w'
  have k1 := hB1 w'
  have k2 := hB2 w'
  rw [e1] at k1
  rw [e2] at k2
  simp only [pow_zero, one_mul] at k0
  have hpoly := one_add_pow_mul_le |y.1| |y.2| (abs_nonneg _) (abs_nonneg _) q
  have ha : |y.1| ^ (2 * q) * ‖F w'‖ ≤ (2 * Real.pi) ^ (2 * q) * B1 := by
    rw [h1, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k1 (by positivity)
  have hb' : |y.2| ^ (2 * q) * ‖F w'‖ ≤ (2 * Real.pi) ^ (2 * q) * B2 := by
    rw [h2, mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k2 (by positivity)
  rw [hG, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖F w'‖ * ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q)
      ≤ ‖F w'‖ * (4 ^ q * (1 + |y.1| ^ (2 * q) + |y.2| ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)
    _ = 4 ^ q * (‖F w'‖ + |y.1| ^ (2 * q) * ‖F w'‖ + |y.2| ^ (2 * q) * ‖F w'‖) := by ring
    _ ≤ 4 ^ q * (B0 + (2 * Real.pi) ^ (2 * q) * B1 + (2 * Real.pi) ^ (2 * q) * B2) := by
        gcongr
    _ = 4 ^ q * (B0 + (2 * Real.pi) ^ (2 * q) * (B1 + B2)) := by ring

/-- **Continuity of a planar propagator** (PROVEN). -/
theorem continuous_shellInverseFourierInterpolation {m : ℝ × ℝ → ℂ} (hm : Continuous m)
    (hcs : HasCompactSupport m) : Continuous (shellInverseFourierInterpolation m) := by
  have hF : Continuous (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ m) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      momentumPairingCLM.continuous₂ (hm.integrable_of_hasCompactSupport hcs)
  have hlin : Continuous fun x : ℝ × ℝ => ((-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) : ℝ × ℝ) :=
    by fun_prop
  have : shellInverseFourierInterpolation m = fun x =>
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ m (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) := by
    funext x
    exact shellInverseFourierInterpolation_eq_scaledFourierIntegral m x
  rw [this]
  exact (hF.comp hlin).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

/-! ### Circle distances -/

theorem circDist_sub_int_mul (L s : ℝ) (k : ℤ) : circDist L (s - L * k) = circDist L s := by
  have hbdd : ∀ t : ℝ, BddBelow (Set.range fun m : ℤ => |t - L * m|) := fun t =>
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun m => ?_
    calc circDist L (s - L * k) ≤ |s - L * k - L * ((m - k : ℤ) : ℝ)| := circDist_le L _ _
      _ = |s - L * m| := by push_cast; ring_nf
  · refine le_ciInf fun m => ?_
    calc circDist L s ≤ |s - L * ((m + k : ℤ) : ℝ)| := circDist_le L _ _
      _ = |s - L * k - L * m| := by push_cast; ring_nf

theorem circDist_eq_abs {L s : ℝ} (hL : 0 ≤ L) (hs : |s| ≤ L / 2) : circDist L s = |s| := by
  apply le_antisymm (circDist_le_abs L s)
  refine le_ciInf fun m => ?_
  by_cases hm : m = 0
  · simp [hm]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have h1 : L ≤ |L * m| := by
      rw [abs_mul, abs_of_nonneg hL]; nlinarith
    have h2 : |L * m| ≤ |s - L * m| + |s| := by
      have := abs_sub_abs_le_abs_sub (L * m) s
      rw [abs_sub_comm] at this
      linarith
    linarith

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The image rows are bounded for `L ≥ 1` (PROVEN). -/
theorem imageRow_le_four {L : ℝ} (hL : 1 ≤ L) (y : ℝ) : imageRow L y ≤ 4 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨hs, hle⟩ := latticeWeight_int_sum y hL0
  have heq : ∀ z : ℤ, latticeWeight (L * z - y) = latticeWeight (y - L * z) := by
    intro z; rw [← latticeWeight_neg]; ring_nf
  have hrow : L * imageRow L y ≤ 2 * (1 + L) := by
    rw [imageRow, ← tsum_mul_left]
    simpa only [heq] using hle
  have : imageRow L y ≤ 2 * (1 + L) / L := by
    rw [le_div_iff₀ hL0]; linarith
  refine this.trans ?_
  rw [div_le_iff₀ hL0]
  linarith

/-- **Decay of every order of the first-shell propagator in the circle distance** (PROVEN). -/
theorem norm_positionPropagator_zero_le_pow (hc : 0 < c0) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      ‖P.positionPropagator c0 L 0 0 w x‖ *
        ((1 + circDist L x.1) ^ q * (1 + circDist L x.2) ^ q) ≤ K := by
  have hdec : ∀ w : ℤˣ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ *
        ((1 + |y.1|) ^ (q + 2) * (1 + |y.2|) ^ (q + 2)) ≤ C := fun w =>
    planar_decay_pow_of_contDiff (P.contDiff_shellMultiplier_zero c0 hc w)
      (P.hasCompactSupport_shellMultiplier_zero c0 hc w) (q + 2)
  obtain ⟨C₁, hC₁, h₁⟩ := hdec 1
  obtain ⟨C₂, hC₂, h₂⟩ := hdec (-1)
  refine ⟨16 * (C₁ + C₂), mul_nonneg (by norm_num) (add_nonneg hC₁ hC₂), fun L hL w x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hC : ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ *
        ((1 + |y.1|) ^ (q + 2) * (1 + |y.2|) ^ (q + 2)) ≤ C₁ + C₂ := by
    intro y
    rcases Int.units_eq_one_or w with hw | hw <;> rw [hw]
    · exact (h₁ y).trans (le_add_of_nonneg_right hC₂)
    · exact (h₂ y).trans (le_add_of_nonneg_left hC₁)
  set W : ℝ × ℝ → ℝ := fun y => (1 + circDist L y.1) ^ q * (1 + circDist L y.2) ^ q with hW
  set G' : ℝ × ℝ → ℂ := fun y =>
    shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y * (W y : ℂ) with hG'
  have hWnn : ∀ y, 0 ≤ W y := fun y =>
    mul_nonneg (pow_nonneg (by linarith [circDist_nonneg L y.1]) _)
      (pow_nonneg (by linarith [circDist_nonneg L y.2]) _)
  have hbound : ∀ y, ‖G' y‖ ≤ (C₁ + C₂) * (latticeWeight y.1 * latticeWeight y.2) := by
    intro y
    have hW0 : 0 ≤ W y := hWnn y
    have hcd1 : 1 + circDist L y.1 ≤ 1 + |y.1| := by linarith [circDist_le_abs L y.1]
    have hcd2 : 1 + circDist L y.2 ≤ 1 + |y.2| := by linarith [circDist_le_abs L y.2]
    have hWle : W y ≤ (1 + |y.1|) ^ q * (1 + |y.2|) ^ q := by
      show (1 + circDist L y.1) ^ q * (1 + circDist L y.2) ^ q ≤ _
      exact mul_le_mul (pow_le_pow_left₀ (by linarith [circDist_nonneg L y.1]) hcd1 q)
        (pow_le_pow_left₀ (by linarith [circDist_nonneg L y.2]) hcd2 q)
        (pow_nonneg (by linarith [circDist_nonneg L y.2]) q) (pow_nonneg (by positivity) q)
    have hp1 : 0 < 1 + |y.1| := by positivity
    have hp2 : 0 < 1 + |y.2| := by positivity
    rw [hG', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
    have hlw : latticeWeight y.1 * latticeWeight y.2 =
        ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2)⁻¹ := by
      simp only [latticeWeight]; rw [mul_inv]
    rw [hlw, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ * W y *
          ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2)
        ≤ ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ *
            ((1 + |y.1|) ^ q * (1 + |y.2|) ^ q) * ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2) := by
          gcongr
      _ = ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ *
            ((1 + |y.1|) ^ (q + 2) * (1 + |y.2|) ^ (q + 2)) := by ring
      _ ≤ C₁ + C₂ := hC y
  have hWper : ∀ k : ℤ × ℤ, W (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) = W x := by
    intro k
    simp only [hW, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul]
  have himg := norm_imageSeries_le hbound hL0 x
  have hseries : ∑' k : ℤ × ℤ, imageSign k * G' (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) =
      (W x : ℂ) * P.positionPropagator c0 L 0 0 w x := by
    rw [P.positionPropagator_zero_eq_image c0 hc hL0 w x, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hG', hWper k]
    ring
  rw [hseries, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hWnn x)] at himg
  have hr1 := imageRow_le_four hL x.1
  have hr2 := imageRow_le_four hL x.2
  have hr1' := imageRow_nonneg L x.1
  have hr2' := imageRow_nonneg L x.2
  calc ‖P.positionPropagator c0 L 0 0 w x‖ * W x = W x * ‖P.positionPropagator c0 L 0 0 w x‖ :=
        mul_comm _ _
    _ ≤ (C₁ + C₂) * (imageRow L x.1 * imageRow L x.2) := himg
    _ ≤ (C₁ + C₂) * (4 * 4) := by gcongr
    _ = 16 * (C₁ + C₂) := by ring

/-- **The planar first-shell propagator is continuous** (PROVEN). -/
theorem continuous_planarShell (hc : 0 < c0) (w : ℤˣ) :
    Continuous (shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)) :=
  continuous_shellInverseFourierInterpolation (P.contDiff_shellMultiplier_zero c0 hc w).continuous
    (P.hasCompactSupport_shellMultiplier_zero c0 hc w)

end GMT20Parameters

end TiltedIsing.Impl.Reference
