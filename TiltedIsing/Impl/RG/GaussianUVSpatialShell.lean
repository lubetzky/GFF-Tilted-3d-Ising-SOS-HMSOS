-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVPartialShellMultiplier
public import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import Mathlib.Tactic

/-!
# Exact spatial scaling for the real-offset shell

The real-offset multiplier has a scale-zero profile independent of `j`.
This file proves the exact rescaling of its inverse Fourier kernel and reduces
the requested shell envelope to a uniform estimate for that scale-zero
profile. The scale-zero Fourier estimate itself remains a separate producer.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG

private theorem packet8GaussianDyadicScale_pos (j : ℕ) :
    0 < Real.rpow 2 (j : ℝ) := Real.rpow_pos_of_pos (by norm_num) _

private theorem packet8GaussianDyadicInv_mul (j : ℕ) :
    Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (j : ℝ) = 1 := by
  have hpow : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) =
      (2 : ℝ) ^ (-(j : ℝ) + (j : ℝ)) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(j : ℝ)) (j : ℝ)).symm
  change (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (j : ℝ) = 1
  rw [hpow]
  simp

private theorem packet8GaussianDyadicScale_mul_inv (j : ℕ) :
    Real.rpow 2 (-(j : ℝ)) * (Real.rpow 2 (j : ℝ))⁻¹ =
      (Real.rpow 2 (j : ℝ))⁻¹ * Real.rpow 2 (-(j : ℝ)) := by ring

private theorem packet8GaussianDispersion_scale (ω : Bool) (s : ℝ) (p : ℝ × ℝ) :
    referenceDensityShellDispersion ω (s • p) =
      (s : ℂ) * referenceDensityShellDispersion ω p := by
  cases ω <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul] <;> ring

/-- The level-`j` partial-shell multiplier is the inverse-dilation of its
unit-offset profile with its degree-minus-one factor. -/
theorem packet8GaussianPartialShellMultiplier_eq_rescaled
    (D : AdaptedInfraredCutoffData) (j : ℕ) (θ : ℝ) (ω : Bool) (p : ℝ × ℝ) :
    packet8GaussianPartialShellMultiplier D j θ ω p =
      (Real.rpow 2 (-(j : ℝ)) : ℂ) *
        packet8GaussianPartialShellMultiplier D 0 θ ω
          (Real.rpow 2 (-(j : ℝ)) • p) := by
  let s := Real.rpow 2 (j : ℝ)
  let t := Real.rpow 2 (-(j : ℝ))
  have hs : 0 < s := packet8GaussianDyadicScale_pos j
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hscale : t * s = 1 := packet8GaussianDyadicInv_mul j
  have hnorm : momentumNorm (t • p) = t * momentumNorm p := momentumNorm_scale p t ht
  have harg₁ : Real.rpow 2 (-(j : ℝ) - θ) * momentumNorm p =
      Real.rpow 2 (-θ) * momentumNorm (t • p) := by
    have hpow : (2 : ℝ) ^ (-θ + -(j : ℝ)) =
        (2 : ℝ) ^ (-θ) * (2 : ℝ) ^ (-(j : ℝ)) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-θ) (-(j : ℝ))
    change (2 : ℝ) ^ (-(j : ℝ) - θ) * momentumNorm p = _
    calc
      _ = (2 : ℝ) ^ (-θ) * ((2 : ℝ) ^ (-(j : ℝ)) * momentumNorm p) := by
        rw [show -(j : ℝ) - θ = -θ + -(j : ℝ) by ring, hpow]
        ring
      _ = (2 : ℝ) ^ (-θ) * momentumNorm (t • p) := by
        rw [hnorm]
        rfl
  have harg₂ : Real.rpow 2 (-(j : ℝ)) * momentumNorm p =
      momentumNorm (t • p) := hnorm.symm
  have hnum : packet8GaussianPartialShellCutoff D j θ p =
      packet8GaussianPartialShellCutoff D 0 θ (t • p) := by
    simp only [packet8GaussianPartialShellCutoff]
    rw [harg₁, harg₂]
    simp
  have hden := packet8GaussianDispersion_scale ω t p
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [packet8GaussianPartialShellMultiplier, packet8GaussianPartialShellMultiplier,
    hnum, hden]
  change ((packet8GaussianPartialShellCutoff D 0 θ (t • p) : ℝ) : ℂ) /
      referenceDensityShellDispersion ω p =
    (t : ℂ) * (((packet8GaussianPartialShellCutoff D 0 θ (t • p) : ℝ) : ℂ) /
      ((t : ℂ) * referenceDensityShellDispersion ω p))
  by_cases hd : referenceDensityShellDispersion ω p = 0
  · simp [hd]
  · field_simp [htC, hd]

/-- Exact inverse-Fourier scaling of the real-offset shell kernel. -/
theorem packet8GaussianPartialShellKernel_eq_rescaled
    (D : AdaptedInfraredCutoffData) (j : ℕ) (θ : ℝ) (ω : Bool) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D j θ ω) x =
      (Real.rpow 2 (j : ℝ) : ℂ) *
        shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D 0 θ ω)
          (Real.rpow 2 (j : ℝ) • x) := by
  let s := Real.rpow 2 (j : ℝ)
  let t := Real.rpow 2 (-(j : ℝ))
  have hs : 0 < s := packet8GaussianDyadicScale_pos j
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hts : t * s = 1 := packet8GaussianDyadicInv_mul j
  have hres := shellInverseFourierInterpolation_rescale
    (packet8GaussianPartialShellMultiplier D 0 θ ω) t ht (s • x)
  have hinv : t • (s • x) = x := by
    rw [smul_smul, hts, one_smul]
  have hsymbol : (fun q => (t : ℂ) *
      packet8GaussianPartialShellMultiplier D 0 θ ω (t • q)) =
      packet8GaussianPartialShellMultiplier D j θ ω := by
    funext q
    simpa [t] using
      (packet8GaussianPartialShellMultiplier_eq_rescaled D j θ ω q).symm
  rw [hsymbol, hinv] at hres
  have htsC : (t : ℂ) * (s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast hts
  calc
    shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D j θ ω) x =
        (1 : ℂ) * shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ ω) x := by simp
    _ = ((s : ℂ) * (t : ℂ)) * shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ ω) x := by
        have hstC : (s : ℂ) * (t : ℂ) = 1 := by
          rw [mul_comm]
          exact htsC
        rw [hstC]
    _ = (s : ℂ) * ((t : ℂ) * shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ ω) x) := by ring
    _ = (s : ℂ) * shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D 0 θ ω) (s • x) := by rw [← hres]

/-- The source-scale envelope follows from one unit-scale Fourier estimate.
The remaining R2 producer is precisely the uniform estimate in `θ` and `ω` below. -/
theorem packet8GaussianPartialShellKernel_envelope_of_unitOffsetDecay
    (D : AdaptedInfraredCutoffData) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hunit : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ ω x,
      ‖shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D 0 θ ω) x‖ ≤
        C * Real.exp (-c * Real.sqrt (momentumNorm x))) :
    ∀ (j : ℕ) {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ ω x,
      ‖shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D j θ ω) x‖ ≤
        C * Real.rpow 2 (j : ℝ) * Real.exp
          (-c * Real.sqrt (Real.rpow 2 (j : ℝ) * momentumNorm x)) := by
  intro j θ hθ₀ hθ₁ ω x
  rw [packet8GaussianPartialShellKernel_eq_rescaled]
  have hs : 0 < Real.rpow 2 (j : ℝ) := packet8GaussianDyadicScale_pos j
  have hnorm : momentumNorm (Real.rpow 2 (j : ℝ) • x) =
      Real.rpow 2 (j : ℝ) * momentumNorm x :=
    momentumNorm_scale x (Real.rpow 2 (j : ℝ)) hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    Real.rpow 2 (j : ℝ) *
        ‖shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D 0 θ ω)
          (Real.rpow 2 (j : ℝ) • x)‖ ≤
      Real.rpow 2 (j : ℝ) *
        (C * Real.exp (-c * Real.sqrt
          (momentumNorm (Real.rpow 2 (j : ℝ) • x)))) :=
      mul_le_mul_of_nonneg_left
        (hunit hθ₀ hθ₁ ω (Real.rpow 2 (j : ℝ) • x)) hs.le
    _ = C * Real.rpow 2 (j : ℝ) * Real.exp
        (-c * Real.sqrt (Real.rpow 2 (j : ℝ) * momentumNorm x)) := by
      rw [hnorm]
      ring

end TiltedIsing.Impl.RG.Weak51

end
