-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeHalfRate
import Mathlib.Tactic

/-! # The native one-source flow on the complex disc -/

public section

open Finset Metric Set

namespace TiltedIsing.Impl.Reference

open Packet7R1 TiltedIsing.Impl.RG

/-- The actual native outgoing readout at complex bare coupling. -/
@[expose] noncomputable def packet7C3ComplexOutgoingDensity (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (w : ℤˣ) : ℂ :=
  gmt20NativeRawSource (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g w w j /
  gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g (j + 1)

/-- Calibration at the initial outgoing readout uses the same complex coupling. -/
@[expose] noncomputable def packet7C3ComplexDensity (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (w : ℤˣ) : ℂ :=
  packet7C3ComplexOutgoingDensity D g j w / packet7C3ComplexOutgoingDensity D g 0 w

@[simp] theorem packet7C3ComplexOutgoingDensity_real (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (w : ℤˣ) :
    packet7C3ComplexOutgoingDensity D g j w = packet7C3OutgoingDensity D g j w := rfl

@[simp] theorem packet7C3ComplexDensity_real (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (w : ℤˣ) :
    packet7C3ComplexDensity D g j w = packet7C3Density D g j w := rfl

/-- See the proof of Proposition 5.50 [`thm:sharp-source-flow`]. Both the native multiplier and the multiplier-normalized
density are holomorphic on the disc chosen before the chart and chirality. -/
@[expose] def Packet7C3NativeOneSourceComplexDisc {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (r : ℝ) (rho : ι → ℤˣ → ℂ → ℂ) : Prop :=
  0 < r ∧ (∃ C : ℝ, 0 < C ∧ ComplexHalfRateOn
    (fun (i : ι × ℤˣ) g j => packet7C3ComplexDensity (D i.1) g j i.2) r C
    (fun i => rho i.1 i.2)) ∧
  (∀ i w g, g ∈ ball (0 : ℂ) r → packet7C3ComplexOutgoingDensity (D i) g 0 w ≠ 0) ∧
  ∀ i (g : ℝ), |g| < r → ∀ j,
    0 < (packet7C3Field (D i) g j).re ∧ (packet7C3Field (D i) g j).im = 0

/-- Restrict the same complex multiplier and native readouts to the real interface. -/
theorem Packet7C3NativeOneSourceComplexDisc.real_halfRate {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r : ℝ} {rho : ι → ℤˣ → ℂ → ℂ}
    (h : Packet7C3NativeOneSourceComplexDisc D r rho) :
    Packet7C3NativeOneSourceHalfRate D r (fun i w g => (rho i w g).re) := by
  obtain ⟨hr, ⟨C, hC, hρ⟩, hinit, hfield⟩ := h
  refine ⟨hr, C, hC, fun i w => ⟨?_, ?_⟩⟩
  · intro g hg
    have hgC : (g : ℂ) ∈ ball (0 : ℂ) r := by
      simpa [mem_ball_zero_iff] using (abs_lt.mpr hg)
    exact ((hρ (i, w)).1 _ hgC).re_ofReal
  · intro g hg
    have hgC : (g : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hg
    have hcast : ((rho i w g).re : ℂ) = rho i w g :=
      Complex.ext (by simp) (by simp [(hρ (i,w)).2.1 g hgC])
    obtain ⟨_, hnear, hclose, b, hb, hbc, e, he⟩ := (hρ (i,w)).2.2.2 g hgC
    have hnorm : |(rho i w g).re - 1| = ‖rho i w g - 1‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one, hcast]
    refine ⟨hfield i g hg, by simpa using hinit i w g hgC, hnorm ▸ hnear,
      hnorm ▸ ?_, b, hb, ?_, e, fun j => ⟨?_, ?_⟩⟩
    · simpa using hclose
    · simpa using hbc
    · rw [hcast]
      simpa using (he j).1
    · simpa only [Complex.norm_real, Real.norm_eq_abs, decay_pow,
        show ∀ y : ℝ, -(1 / 2 : ℝ) * y = -y / 2 by intro y; ring] using (he j).2

/-- The complex-disc consequence of the signed lag estimates on the actual
native coupling, with the UV calibration and ordinary comparison displayed. -/
theorem packet7C3NativeOneSourceComplexDisc_of_signed_lags {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (K : ι → ℤˣ → ℕ → ℕ → ℂ → ℂ)
    {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hUVRestart : ∀ i w g, g ∈ ball (0 : ℂ) d →
      ‖packet7C3ComplexOutgoingDensity (D i) g 0 w - 1‖ ≤ A * ‖g‖)
    (hAllDepthComparison : ∀ i,
      (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
        ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
      (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
      ∀ j g, g ∈ ball (0 : ℂ) d →
        ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
        ‖nativeCarry (D i) (j + 1) g - nativeCarry (D i) j g‖ ≤
          A * ‖g‖ * decay (1 / 2) ^ j)
    (hSignedRows : ∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j,
      packet7C3ComplexDensity (D i) g (j + 1) w =
        nativeCarry (D i) j g * packet7C3ComplexDensity (D i) g j w +
          ∑ l ∈ range (j + 1), K i w j l g * packet7C3ComplexDensity (D i) g (j - l) w)
    (hLagHolomorphic : ∀ i w j l, l ≤ j → DifferentiableOn ℂ (K i w j l) (ball 0 d))
    (hOneSourcePath : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w j l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l)
    (hShiftedPaths : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w (j + 1) l g - K i w j l g‖ ≤
        A * ‖g‖ * decay (1 / 8) ^ l *
          (decay (5 / 8) ^ j +
            ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h))
    (hLagReflection : ∀ i w j l, l ≤ j → ∀ g : ℝ, |g| < d → (K i w j l g).im = 0) :
    ∃ r rho, r ≤ d ∧ Packet7C3NativeOneSourceComplexDisc D r rho := by
  let d' := min d (1 / (2 * A))
  let M := 1 + 1 / (1 - decay (1 / 8))
  have hd' : 0 < d' := lt_min hd (by positivity)
  have hθ : 0 < 1 - decay (1 / 8) := sub_pos.mpr (decay_lt_one (by norm_num))
  have hM : 1 ≤ M := le_add_of_nonneg_right (one_div_pos.mpr hθ).le
  have hAM : A ≤ A * M := le_mul_of_one_le_right hA.le hM
  have hd'd : d' ≤ d := min_le_left ..
  have hsub : ball (0 : ℂ) d' ⊆ ball 0 d := ball_subset_ball hd'd
  have hinit (i : ι) (w : ℤˣ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) d') :
      packet7C3ComplexOutgoingDensity (D i) g 0 w ≠ 0 := by
    intro hz
    have h := hUVRestart i w g (hsub hg)
    rw [hz, zero_sub, norm_neg, norm_one] at h
    have hg' := (mem_ball_zero_iff.mp hg).trans_le (min_le_right d (1 / (2 * A)))
    have hlt := (lt_div_iff₀ (show 0 < 2 * A by positivity)).mp hg'
    linarith [show ‖g‖ * (2 * A) = 2 * (A * ‖g‖) by ring]
  obtain ⟨r, C, hr, hrd, hC, rho, h⟩ := complex_halfRate_of_signed_lags
    (fun (i : ι × ℤˣ) g j => packet7C3ComplexDensity (D i.1) g j i.2)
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
    (fun i g hg => by rw [packet7C3ComplexDensity, div_self (hinit i.1 i.2 g hg)])
    (fun i g hg => hSignedRows i.1 i.2 g (hsub hg))
  refine ⟨r, fun i w => rho (i,w), hrd.trans hd'd, hr, ⟨C, hC, h⟩, ?_, ?_⟩
  · exact fun i w g hg => hinit i w g (ball_subset_ball hrd hg)
  · exact fun i g hg => nativeField_pos_of_divisors
      ((hAllDepthComparison i).1 g ((hg.trans_le hrd).trans_le hd'd))

end TiltedIsing.Impl.Reference
