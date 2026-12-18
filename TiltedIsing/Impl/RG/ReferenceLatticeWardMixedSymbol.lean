-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardChainLimit
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum
import TiltedIsing.Impl.RG.SharpTwoEdgeChainLimit
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import Mathlib.Tactic

/-! # Summing the nonzero-transfer limit on the physical periodic grid -/

public section

namespace TiltedIsing.Impl.RG

/-- The common physical covariance factor used in the Ward multiplier. -/
@[expose] noncomputable def referenceLatticeWardBubbleScale (P : GMT20WardTorusParameters) : ℂ :=
  ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹ ^ 2

/-- The mixed chains sum to the Gaussian Ward multiplier at the actual periodic momentum.
The smallness premise is the scalar geometric-series domain for the physical bare coupling. -/
theorem referenceLatticeWardExplicitChain_hasSum_symbol_of_gaussianWidth
    (P : GMT20WardTorusParameters) {ρ : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P ρ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) :
    let d := referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)
    let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
    ‖d * a‖ < 1 →
    HasSum (fun r => referenceLatticeWardExplicitChain P B k ω r * (P.bareQuartic : ℂ) ^ r)
      (gmt20WardSymbol d a (ρ • referenceLatticePeriodicMomentum B k)) := by
  intro d a h
  let p := referenceLatticePeriodicMomentum B k
  let f : ℂ := (Real.exp (-((ρ * p.1) ^ 2 + (ρ * p.2) ^ 2) / 4) : ℝ)
  let v := (P.wavefunction.val : ℂ) ^ 2 *
    P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B (-k))
  let g : ℂ := P.bareQuartic
  have hv : g * v = a * f := by
    dsimp only [v, a, f, g, p]
    rw [referenceLatticeWardPeriodicMomentum_neg, hP]
    simp only [referenceLatticeWardGaussianWidthWeight, Prod.fst_zero, Prod.snd_zero,
      zero_mul, add_zero, neg_zero, zero_sub, ← neg_div, Prod.fst_neg, Prod.snd_neg, neg_sq]
    have he : -(ρ ^ 2 * ((referenceLatticePeriodicMomentum B k).1 ^ 2 +
        (referenceLatticePeriodicMomentum B k).2 ^ 2)) / 4 =
      -((ρ * (referenceLatticePeriodicMomentum B k).1) ^ 2 +
        (ρ * (referenceLatticePeriodicMomentum B k).2) ^ 2) / 4 := by ring
    rw [he]
    push_cast
    ring
  have hf : ‖f‖ ≤ 1 := by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
  have hs : ‖d * (g * v)‖ < 1 := by
    rw [hv, ← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans_lt h
  have hsum := referenceLatticeExplicitBubble_mixedChain_hasSum_ward B hB (-k)
    (neg_ne_zero.mpr hk) (referenceLatticeWardBubbleScale P) (g * v) (!ω) hs
  simp only [Bool.not_not] at hsum
  have ht :
      HasSum (fun r => referenceLatticeWardExplicitChain P B k ω r * g ^ r)
      (-(d * -(d * (g * v))) / (1 - (-(d * (g * v))) ^ 2)) := by
    apply hsum.congr_fun
    intro r
    have hscale := referenceDensityAlternatingChain_smul
      (fun c => -referenceLatticeWardBubbleScale P * referenceLatticeExplicitBubble B c (-k))
      v 1 g r (!ω) ω
    simp only [one_mul, one_pow] at hscale
    rw [hscale, mul_comm (g ^ r)]
    rfl
  rw [hv] at ht
  exact ht

/-- The chain sum for the unit-width potential. -/
theorem referenceLatticeWardExplicitChain_hasSum_symbol
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool) :
    let d := referenceLatticeWardBubbleScale P / ((4 * Real.pi : ℝ) : ℂ)
    let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
    ‖d * a‖ < 1 →
    HasSum (fun r => referenceLatticeWardExplicitChain P B k ω r * (P.bareQuartic : ℂ) ^ r)
      (gmt20WardSymbol d a (referenceLatticePeriodicMomentum B k)) := by
  simpa only [one_smul] using referenceLatticeWardExplicitChain_hasSum_symbol_of_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) B hB k hk ω

end TiltedIsing.Impl.RG
