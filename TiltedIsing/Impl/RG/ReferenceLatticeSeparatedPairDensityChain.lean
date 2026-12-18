-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardExplicitChain
import all TiltedIsing.Impl.RG.SharpTwoEdgeWardChains
import Mathlib.Tactic

/-! # Free-subtracted equal-chirality chains at separated points -/

public section

namespace TiltedIsing.Impl.RG

/-- The positive-order part of the equal-chirality chain is a geometric sum
whose numerator has two interaction factors. -/
theorem referenceDensityAlternatingChain_same_correction_hasSum
    (A : Bool → ℂ) (v : ℂ) (ω : Bool) (h : ‖A ω * A (!ω) * v ^ 2‖ < 1) :
    let q := A ω * A (!ω) * v ^ 2
    HasSum (fun r => referenceDensityAlternatingChain A v (r + 1) ω ω)
      (A ω * q / (1 - q)) := by
  intro q
  let f r := referenceDensityAlternatingChain A v (r + 1) ω ω
  have hOdd (n : ℕ) : f (2 * n) = 0 := by
    dsimp only [f]
    induction n with
    | zero =>
      cases ω <;> simp [referenceDensityAlternatingChain]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
        referenceDensityAlternatingChain_add_two, ih, mul_zero]
  have hEven (n : ℕ) : f (2 * n + 1) = (A ω * q) * q ^ n := by
    dsimp only [f]
    induction n with
    | zero =>
      change referenceDensityAlternatingChain A v (0 + 2) ω ω = _
      rw [referenceDensityAlternatingChain_add_two, referenceDensityAlternatingChain,
        ite_eq_left rfl, pow_zero, mul_one]
      exact mul_comm _ _
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 + 1 = (2 * n + 1 + 1) + 2 by omega,
        referenceDensityAlternatingChain_add_two, ih, pow_succ]
      change q * (A ω * q * q ^ n) = _
      ring
  have hzero : HasSum (fun n => f (2 * n)) 0 :=
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0).congr_fun hOdd
  have hgeom : HasSum (fun n => f (2 * n + 1)) ((A ω * q) * (1 - q)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one h).mul_left (A ω * q)).congr_fun hEven
  simpa only [zero_add, div_eq_mul_inv] using (HasSum.even_add_odd (f := f) hzero hgeom)

/-- For a nonzero transfer on the general lattice, the equal-chirality
free-subtracted chain sums with the same denominator as the mixed channel.
The extra squared potential makes the correction summable in the transfer. -/
theorem referenceLatticeExplicitBubble_sameChain_correction_hasSum
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (scale v : ℂ) (ω : Bool)
    (h : ‖(scale / ((4 * Real.pi : ℝ) : ℂ)) * v‖ < 1) :
    let c := scale / ((4 * Real.pi : ℝ) : ℂ)
    let β a := -scale * referenceLatticeExplicitBubble B a k
    let q := (c * v) ^ 2
    HasSum (fun r => referenceDensityAlternatingChain β v (r + 1) ω ω)
      (β ω * q / (1 - q)) := by
  intro c β q
  have hπ : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hD (a : Bool) := referenceLatticePeriodicDiracDispersion_ne_zero B hB a hk
  have hProd : β ω * β (!ω) = c ^ 2 := by
    simp only [β, c, referenceLatticeExplicitBubble, Bool.not_not]
    field_simp [hπ, hD]
  have hq : β ω * β (!ω) * v ^ 2 = q := by
    rw [hProd]
    exact (mul_pow c v 2).symm
  have hnorm : ‖q‖ < 1 := by
    rw [show q = (c * v) ^ 2 from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have hsum := referenceDensityAlternatingChain_same_correction_hasSum β v ω
    (hq ▸ hnorm)
  simpa only [hq] using hsum

/-- Uniform Gaussian majorant for the explicit free-subtracted density chain.
The bound is independent of the period shape and area. Here the parameter
z is the coupling factor before multiplication by the Fourier sample v. -/
theorem referenceLatticeExplicitBubble_sameChain_correction_norm_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) (hk : k ≠ 0) (scale z v : ℂ) (ω : Bool) (hv : ‖v‖ ≤ 1)
    (h : ‖(scale / ((4 * Real.pi : ℝ) : ℂ)) * z‖ < 1) :
    let c := scale / ((4 * Real.pi : ℝ) : ℂ)
    let β := -scale * referenceLatticeExplicitBubble B ω k
    let q := (c * z * v) ^ 2
    ‖β * q / (1 - q)‖ ≤
      (‖scale‖ * (4 * Real.pi)⁻¹ * ‖c * z‖ ^ 2 / (1 - ‖c * z‖ ^ 2)) * ‖v‖ ^ 2 := by
  intro c β q
  have hsmall : ‖c * z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h (by decide)
  have hq : ‖q‖ = ‖c * z‖ ^ 2 * ‖v‖ ^ 2 := by
    dsimp only [q]
    rw [norm_pow, norm_mul, mul_pow]
  have hq_le : ‖q‖ ≤ ‖c * z‖ ^ 2 := by
    rw [hq]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
  have hden : 1 - ‖c * z‖ ^ 2 ≤ ‖1 - q‖ := by
    have htri := norm_add_le (1 - q) q
    rw [sub_add_cancel, norm_one] at htri
    linarith
  have hβ : ‖β‖ = ‖scale‖ * (4 * Real.pi)⁻¹ := by
    rw [show β = -scale * referenceLatticeExplicitBubble B ω k from rfl, norm_mul, norm_neg,
      norm_referenceLatticeExplicitBubble B hB k hk ω]
  rw [norm_div, norm_mul, hβ, hq, ← mul_assoc]
  calc
    _ ≤ (‖scale‖ * (4 * Real.pi)⁻¹ * ‖c * z‖ ^ 2 * ‖v‖ ^ 2) /
        (1 - ‖c * z‖ ^ 2) := by gcongr
    _ = _ := by ring

end TiltedIsing.Impl.RG
