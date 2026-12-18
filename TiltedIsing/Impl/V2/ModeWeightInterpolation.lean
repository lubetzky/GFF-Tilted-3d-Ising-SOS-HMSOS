-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.ModeWeight
import Mathlib.Analysis.MeanInequalities

/-! # Interpolation of weighted Fourier square sums -/

public section

namespace TiltedIsing.V2

/-- Hölder interpolation between two summable weighted square energies gives summability
and the interpolated energy bound at every intermediate Sobolev index (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem modeWeight_sq_tsum_interpolate {t s : ℝ} (hts : t < s) (hs3 : s < 3)
    (a : (ℤ × ℤ) × Bool → ℝ)
    (h3 : Summable fun i ↦ modeWeight 3 i.1 ^ 2 * a i ^ 2)
    (ht : Summable fun i ↦ modeWeight t i.1 ^ 2 * a i ^ 2) :
    Summable (fun i ↦ modeWeight s i.1 ^ 2 * a i ^ 2) ∧
      ∑' i, modeWeight s i.1 ^ 2 * a i ^ 2 ≤
        (∑' i, modeWeight 3 i.1 ^ 2 * a i ^ 2) ^ ((s - t) / (3 - t)) *
          (∑' i, modeWeight t i.1 ^ 2 * a i ^ 2) ^ ((3 - s) / (3 - t)) := by
  let θ := (s - t) / (3 - t)
  let η := (3 - s) / (3 - t)
  have hden : 0 < 3 - t := sub_pos.mpr (hts.trans hs3)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hts) hden
  have hη : 0 < η := div_pos (sub_pos.mpr hs3) hden
  have hone : θ + η = 1 := by
    dsimp [θ, η]
    rw [← add_div, show s - t + (3 - s) = 3 - t by ring, div_self hden.ne']
  have hindex : 3 * θ + t * η = s := by
    dsimp [θ, η]
    field_simp
    ring
  let energy (r : ℝ) (i : (ℤ × ℤ) × Bool) := modeWeight r i.1 ^ 2 * a i ^ 2
  have henergy (r : ℝ) (i : (ℤ × ℤ) × Bool) : 0 ≤ energy r i := by
    dsimp [energy]
    positivity
  let f := fun i => energy 3 i ^ θ
  let g := fun i => energy t i ^ η
  have hf (i) : f i ^ θ⁻¹ = energy 3 i := by
    dsimp [f]
    rw [← Real.rpow_mul (henergy 3 i), mul_inv_cancel₀ hθ.ne', Real.rpow_one]
  have hg (i) : g i ^ η⁻¹ = energy t i := by
    dsimp [g]
    rw [← Real.rpow_mul (henergy t i), mul_inv_cancel₀ hη.ne', Real.rpow_one]
  have hpoint (i) : f i * g i = energy s i := by
    let b := 1 + (i.1.1 : ℝ) ^ 2 + (i.1.2 : ℝ) ^ 2
    have hb : 0 < b := by dsimp [b]; positivity
    have hpow (r : ℝ) : energy r i = b ^ (-r) * a i ^ 2 := by
      change (b ^ (-r / 2)) ^ 2 * a i ^ 2 = _
      rw [← Real.rpow_two, ← Real.rpow_mul hb.le, show (-r / 2) * 2 = -r by ring]
    dsimp only [f, g]
    rw [hpow, hpow, hpow, Real.mul_rpow (Real.rpow_nonneg hb.le _) (sq_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hb.le _) (sq_nonneg _),
      ← Real.rpow_mul hb.le, ← Real.rpow_mul hb.le]
    calc
      _ = (b ^ (-(3 : ℝ) * θ) * b ^ (-t * η)) * ((a i ^ 2) ^ θ * (a i ^ 2) ^ η) := by ring
      _ = _ := by
        rw [← Real.rpow_add hb, ← Real.rpow_add_of_nonneg (sq_nonneg _) hθ.le hη.le,
          hone, Real.rpow_one, show -(3 : ℝ) * θ + -t * η = -s by linarith]
  have h :=
    Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg (f := f) (g := g)
      (Real.HolderConjugate.inv_inv hθ hη hone)
      (fun i => Real.rpow_nonneg (henergy 3 i) θ)
      (fun i => Real.rpow_nonneg (henergy t i) η)
      (by simpa only [hf] using h3) (by simpa only [hg] using ht)
  simpa only [hpoint, hf, hg, one_div, inv_inv] using h

end TiltedIsing.V2
