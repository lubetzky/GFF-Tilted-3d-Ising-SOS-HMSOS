-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianSobolev
public import TiltedIsing.Impl.RG.ReferenceLatticeWardCarrierModulation
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import Mathlib.Tactic

/-! # Physical shifts and decay of general-lattice transfer labels -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The shift in integer labels corresponding to a physical shift. -/
@[expose] noncomputable def referenceLatticeWardLabelShift (B : Matrix (Fin 2) (Fin 2) ℝ)
    (a : ℝ × ℝ) : ℝ × ℝ :=
  (momentumPairing (referenceLatticePeriodicMomentum B (1, 0)) a,
    momentumPairing (referenceLatticePeriodicMomentum B (0, 1)) a)

/-- The label character is the exponential of the physical momentum pairing. -/
theorem referenceLatticeWardMomentumCharacter_eq
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ × ℝ) (k : ℤ × ℤ) :
    referenceDensityMomentumCharacter (referenceLatticeWardLabelShift B a) k =
      (Real.exp (momentumPairing (referenceLatticePeriodicMomentum B k) a) : ℂ) := by
  rw [Complex.ofReal_exp]
  unfold referenceDensityMomentumCharacter referenceLatticeWardLabelShift
    referenceLatticePeriodicMomentum referenceLatticeMatrixApply momentumPairing
  simp
  ring

/-- Reflection negates the periodic physical momentum. -/
theorem referenceLatticeWardPeriodicMomentum_neg
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    referenceLatticePeriodicMomentum B (-k) = -referenceLatticePeriodicMomentum B k := by
  ext <;> simp [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply] <;> ring

/-- The shifted Gaussian in integral Fourier normalization is the oriented carrier modulation
of the unshifted sample. -/
theorem referenceLatticeWardModulatedSample_eq_physical
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ × ℝ) :
    referenceDensityModulatedSample (referenceLatticeWardLabelShift B a)
        (fun k => (referenceLatticeWardGaussianWeight 0 (referenceLatticePeriodicMomentum B k) : ℂ)) =
      fun k => (referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B k) : ℂ) := by
  funext k
  rw [referenceDensityModulatedSample, referenceLatticeWardMomentumCharacter_eq,
    referenceLatticeWardPeriodicMomentum_neg, ← Complex.ofReal_mul]
  unfold referenceLatticeWardGaussianWeight
  rw [← Real.exp_add]
  congr 2
  simp [momentumPairing]
  ring

/-- One of the four unit coordinate shifts has a negative pairing of magnitude at least half
the Euclidean momentum norm. -/
theorem referenceLatticeWard_exists_unitShift_pairing_le (p : ℝ × ℝ) :
    ∃ a : ℝ × ℝ, a.1 ^ 2 + a.2 ^ 2 ≤ 1 ∧
      momentumPairing p a ≤ -momentumNorm p / 2 := by
  have hnorm : momentumNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ momentumNorm p := momentumNorm_nonneg _
  by_cases h : |p.2| ≤ |p.1|
  · have h1 : momentumNorm p ≤ 2 * |p.1| := by
      have hs := pow_le_pow_left₀ (abs_nonneg p.2) h 2
      rw [sq_abs, sq_abs] at hs
      apply (sq_le_sq₀ hnonneg (by positivity)).mp
      rw [hnorm, mul_pow, sq_abs]
      nlinarith [sq_nonneg p.1]
    by_cases hp : 0 ≤ p.1
    · refine ⟨(-1, 0), by norm_num, ?_⟩
      rw [abs_of_nonneg hp] at h1
      simp [momentumPairing]
      linarith
    · refine ⟨(1, 0), by norm_num, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hp)] at h1
      simp [momentumPairing]
      linarith
  · have h2 : momentumNorm p ≤ 2 * |p.2| := by
      have hs := pow_le_pow_left₀ (abs_nonneg p.1) (le_of_lt (lt_of_not_ge h)) 2
      rw [sq_abs, sq_abs] at hs
      apply (sq_le_sq₀ hnonneg (by positivity)).mp
      rw [hnorm, mul_pow, sq_abs]
      nlinarith [sq_nonneg p.2]
    by_cases hp : 0 ≤ p.2
    · refine ⟨(0, -1), by norm_num, ?_⟩
      rw [abs_of_nonneg hp] at h2
      simp [momentumPairing]
      linarith
    · refine ⟨(0, 1), by norm_num, ?_⟩
      rw [abs_of_neg (lt_of_not_ge hp)] at h2
      simp [momentumPairing]
      linarith

/-- The two-source Cauchy loss can be absorbed by half of the modulation's physical decay. -/
theorem referenceLatticeWardSobolevWeight_mul_exp_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    referenceLatticeWardSobolevWeight B k *
      Real.exp (-momentumNorm (referenceLatticePeriodicMomentum B k) / 2) ≤
    65536 * Real.exp (-momentumNorm (referenceLatticePeriodicMomentum B k) / 4) := by
  let r := momentumNorm (referenceLatticePeriodicMomentum B k)
  have hr : 0 ≤ r := momentumNorm_nonneg _
  change (1 + r ^ 2) ^ 2 * Real.exp (-r / 2) ≤ _
  have h₁ : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have h₂ : 1 + r ≤ 16 * Real.exp (r / 16) := by
    linarith [Real.add_one_le_exp (r / 16)]
  calc
    _ ≤ (16 * Real.exp (r / 16)) ^ 4 * Real.exp (-r / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc
        (1 + r ^ 2) ^ 2 ≤ ((1 + r) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h₁ 2
        _ = (1 + r) ^ 4 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h₂ 4
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

/-- Invertible periods convert physical momentum decay to decay in the integer transfer labels. -/
theorem referenceLatticeWard_exists_labelDecay (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ k : ℤ × ℤ, b * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ≤
      momentumNorm (referenceLatticePeriodicMomentum B k) / 4 := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_periodicMomentum_label_bound B hB
  refine ⟨(8 * C)⁻¹, by positivity, fun k => ?_⟩
  let r := momentumNorm ((k.1 : ℝ), (k.2 : ℝ))
  have hr : 0 ≤ r := momentumNorm_nonneg _
  have hrsq : r ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have h₁ : |(k.1 : ℝ)| ≤ r := by nlinarith [sq_abs (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have h₂ : |(k.2 : ℝ)| ≤ r := by nlinarith [sq_abs (k.2 : ℝ), sq_nonneg (k.1 : ℝ)]
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 8 * C)]
  linarith [hbound k]

end TiltedIsing.Impl.RG
