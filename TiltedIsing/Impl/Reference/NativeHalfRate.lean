-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeField
public import TiltedIsing.Impl.Reference.HalfRate
import Mathlib.Tactic

/-! # Conditional one-source half-rate on the native Appendix C.3 run -/

public section

open Finset Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG Packet7R1

/-- Comparison with the pure constant-history divisor controls the successive
change of the native carry. Each of the two comparison errors is charged
at its own shell before taking the reciprocal. -/
theorem nativeCarry_bounds_of_divisor_comparison {D : AdaptedInfraredCutoffData}
    {g : ℂ} (pure : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) (hsmall : A * ‖g‖ ≤ 1 / 2)
    (hnear : ∀ k, ‖nativeDivisor D g k - 1‖ ≤ A * ‖g‖)
    (hcomparison : ∀ j, ‖nativeDivisor D g (j + 1) - pure j‖ ≤
      A * ‖g‖ * decay (1 / 2) ^ j)
    (hpure : ∀ j, ‖pure (j + 1) - pure j‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j) :
    ∀ j, ‖nativeCarry D j g - 1‖ ≤ 2 * A * ‖g‖ ∧
      ‖nativeCarry D (j + 1) g - nativeCarry D j g‖ ≤
        12 * A * ‖g‖ * decay (1 / 2) ^ j := by
  let x := nativeDivisor D g
  have hnorm (k : ℕ) : (1 / 2 : ℝ) ≤ ‖x k‖ := by
    have ht := norm_add_le (x k) (1 - x k)
    rw [add_comm (x k), sub_add_cancel, norm_one, norm_sub_rev] at ht
    linarith [hnear k]
  have hpos (k : ℕ) : 0 < ‖x k‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hnorm k)
  have hne (k : ℕ) : x k ≠ 0 := norm_pos_iff.mp (hpos k)
  intro j
  have hstep : ‖x (j + 1 + 1) - x (j + 1)‖ ≤ 3 * (A * ‖g‖ * decay (1 / 2) ^ j) := by
    have hnext : ‖x (j + 1 + 1) - pure (j + 1)‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j := by
      refine (hcomparison (j + 1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg halfRate_pos.le _) halfRate_lt_one.le
    have hsum : x (j + 1 + 1) - x (j + 1) =
        (x (j + 1 + 1) - pure (j + 1)) +
          ((pure (j + 1) - pure j) + (pure j - x (j + 1))) := by ring
    rw [hsum]
    exact (norm_add_le _ _).trans (by
      have hlast : ‖pure j - x (j + 1)‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j := by
        rw [norm_sub_rev]
        exact hcomparison j
      have h := add_le_add hnext ((norm_add_le _ _).trans (add_le_add (hpure j) hlast))
      linarith only [h])
  constructor
  · calc
      ‖nativeCarry D j g - 1‖ = ‖(x (j + 1))⁻¹ - (1 : ℂ)⁻¹‖ := by simp only [nativeCarry, x, inv_one]
      _ = ‖x (j + 1) - 1‖ / ‖x (j + 1)‖ := by
        rw [inv_sub_inv (hne _) one_ne_zero, mul_one, norm_div, norm_sub_rev]
      _ ≤ 2 * A * ‖g‖ := by
        apply (div_le_iff₀ (hpos _)).mpr
        calc
          _ ≤ A * ‖g‖ := hnear (j + 1)
          _ = (2 * A * ‖g‖) * (1 / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm _) (by positivity)
  · change ‖(x (j + 1 + 1))⁻¹ - (x (j + 1))⁻¹‖ ≤ _
    rw [inv_sub_inv (hne _) (hne _), norm_div, norm_mul, norm_sub_rev]
    apply (div_le_iff₀ (mul_pos (hpos _) (hpos _))).mpr
    calc
      _ ≤ 3 * (A * ‖g‖ * decay (1 / 2) ^ j) := hstep
      _ = (12 * A * ‖g‖ * decay (1 / 2) ^ j) * ((1 / 2) * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hnorm _) (hnorm _) (by norm_num) (norm_nonneg _))
        (by positivity [halfRate_pos])

/-- Conditional consumer of the native signed one-source rows. The named
restart premise concerns only calibration of the initial outgoing density.
The named comparison premise concerns the native divisor and its direct carry.
The signed recursion, path estimates and real symmetry of its lag rows are
separate inputs on the same complex disc. -/
theorem packet7C3NativeOneSourceHalfRate_of_signed_lags {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (K : ι → ℤˣ → ℕ → ℕ → ℂ → ℂ)
    {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hUVRestart : ∀ i w (g : ℝ), |g| < d →
      ‖packet7C3OutgoingDensity (D i) g 0 w - 1‖ ≤ A * |g|)
    (hAllDepthComparison : ∀ i,
      (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
        ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
      (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
      ∀ j g, g ∈ ball (0 : ℂ) d →
        ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
        ‖nativeCarry (D i) (j + 1) g - nativeCarry (D i) j g‖ ≤
          A * ‖g‖ * decay (1 / 2) ^ j)
    (hSignedRows : ∀ i w (g : ℝ), |g| < d → ∀ j,
      packet7C3Density (D i) g (j + 1) w =
        nativeCarry (D i) j g * packet7C3Density (D i) g j w +
          ∑ l ∈ range (j + 1), K i w j l g * packet7C3Density (D i) g (j - l) w)
    (hLagHolomorphic : ∀ i w j l, l ≤ j → DifferentiableOn ℂ (K i w j l) (ball 0 d))
    (hOneSourcePath : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w j l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l)
    (hShiftedPaths : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w (j + 1) l g - K i w j l g‖ ≤
        A * ‖g‖ * decay (1 / 8) ^ l *
          (decay (5 / 8) ^ j +
            ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h))
    (hLagReflection : ∀ i w j l, l ≤ j → ∀ g : ℝ, |g| < d → (K i w j l g).im = 0) :
    ∃ r rho, r ≤ d ∧ Packet7C3NativeOneSourceHalfRate D r rho := by
  let d' := min d (1 / (2 * A))
  let M := 1 + 1 / (1 - decay (1 / 8))
  have hd' : 0 < d' := lt_min hd (by positivity)
  have hθ : 0 < 1 - decay (1 / 8) := sub_pos.mpr (decay_lt_one (by norm_num))
  have hM : 1 ≤ M := le_add_of_nonneg_right (one_div_pos.mpr hθ).le
  have hAM : A ≤ A * M := le_mul_of_one_le_right hA.le hM
  have hd'd : d' ≤ d := min_le_left ..
  have hsub : ball (0 : ℂ) d' ⊆ ball 0 d := ball_subset_ball hd'd
  have hinit (i : ι) (w : ℤˣ) (g : ℝ) (hg : |g| < d') :
      packet7C3OutgoingDensity (D i) g 0 w ≠ 0 := by
    intro hz
    have h := hUVRestart i w g (hg.trans_le hd'd)
    rw [hz, zero_sub, norm_neg, norm_one] at h
    have hg' := hg.trans_le (min_le_right d (1 / (2 * A)))
    have hlt := (lt_div_iff₀ (show 0 < 2 * A by positivity)).mp hg'
    linarith [show |g| * (2 * A) = 2 * (A * |g|) by ring]
  obtain ⟨r, C, hr, hrd, hC, rho, h⟩ := halfRate_of_signed_lags
    (fun (i : ι × ℤˣ) g j => packet7C3Density (D i.1) g j i.2)
    (fun i => nativeCarry (D i.1)) (fun i => K i.1 i.2) hd' (hA.trans_le hAM)
    (fun i j => ((hAllDepthComparison i.1).2.1 j).mono hsub)
    (fun i j l hl => (hLagHolomorphic i.1 i.2 j l hl).mono hsub)
    (fun i j g hg => by
      obtain ⟨h₁, h₂⟩ := (hAllDepthComparison i.1).2.2 j g (hsub hg)
      have hb := mul_le_mul_of_nonneg_right hAM (norm_nonneg g)
      exact ⟨h₁.trans hb, h₂.trans (mul_le_mul_of_nonneg_right hb
        (pow_nonneg halfRate_pos.le _))⟩)
    (fun i j l hl g hg => by
      refine ⟨(hOneSourcePath i.1 i.2 j l hl g (hsub hg)).trans ?_,
        (hShiftedPaths i.1 i.2 j l hl g (hsub hg)).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM (norm_nonneg g))
          (pow_nonneg (decay_pos _).le _)
      · calc
          _ ≤ A * ‖g‖ * decay (1 / 8) ^ l * (M * decay (1 / 2) ^ j) :=
            mul_le_mul_of_nonneg_left (marked_convolution_le j)
              (by positivity [decay_pos (1 / 8)])
          _ = _ := by ring)
    (fun i j g hg => by
      rw [nativeCarry, Complex.inv_im, ((hAllDepthComparison i.1).1 g (hg.trans_le hd'd)
        (j + 1)).1, neg_zero, zero_div])
    (fun i j l hl g hg => hLagReflection i.1 i.2 j l hl g (hg.trans_le hd'd))
    (fun i g hg => by rw [packet7C3Density, div_self (hinit i.1 i.2 g hg)])
    (fun i g hg => hSignedRows i.1 i.2 g (hg.trans_le hd'd))
  refine ⟨r, fun i w => rho (i,w), hrd.trans hd'd, hr, C, hC, fun i w => ⟨(h (i,w)).1, ?_⟩⟩
  intro g hg
  have hgd' := hg.trans_le hrd
  obtain ⟨hnear, hclose, b, hb, hbc, e, he⟩ := (h (i,w)).2 g hg
  refine ⟨nativeField_pos_of_divisors ((hAllDepthComparison i).1 g (hgd'.trans_le hd'd)),
    hinit i w g hgd', hnear, hclose, b, hb, hbc, e, fun j => ⟨(he j).1, ?_⟩⟩
  simpa only [decay_pow, show ∀ y : ℝ, -(1 / 2 : ℝ) * y = -y / 2 by intro y; ring]
    using (he j).2

end TiltedIsing.Impl.Reference
