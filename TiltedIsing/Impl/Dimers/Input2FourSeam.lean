-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2PatternExpansion
public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs

import Mathlib.Tactic

/-!
# The four-seam pattern formula on the square honeycomb torus

This module is stage C of the proof of the weighted bulk local statistics input. Under the
torus parity-sign input and the invertibility of the four seam-twisted Kasteleyn
matrices `K_τ`, the probability of a pattern under the free torus law is
`∑_τ λ_τ ∏_i K_τ (q i) (c i) · det [K_τ⁻¹ (c j) (q i)]`, where the weights `λ_τ` do not depend on
the pattern, sum to one and have modulus at most one. This is the four-seam formula of Cohn,
Kenyon, Propp, A variational principle for domino tilings, 2001 (arXiv:math/0008220), quoted as
Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), Theorem 4.2.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

variable (n : ℕ) (w : LiquidHoneycombWeights)

/-- The seam-twisted Kasteleyn matrix of the twist `τ`, with the signs `squareTorusSeamSign`. -/
noncomputable abbrev squareTorusSeamKasteleynMatrix (τ : Bool × Bool) :
    Matrix (ZMod (n + 3) × ZMod (n + 3)) (ZMod (n + 3) × ZMod (n + 3)) ℂ :=
  squareTorusTwistedKasteleynMatrix n w (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2)

/-- The weight of the twist `τ` in the four-seam formula: the parity Fourier coefficient times
the twisted determinant, divided by the partition function. -/
noncomputable def squareTorusFourSeamWeight (hInput : HoneycombTorusParitySignInput)
    (τ : Bool × Bool) : ℂ :=
  ((torusParityFourierCoeff (squareTorusParitySectorSign n hInput)
      (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
    Matrix.det (squareTorusSeamKasteleynMatrix n w τ) /
      (squareTorusPartitionFunction n w : ℂ)

/-- The four-seam weights sum to one. -/
theorem squareTorusFourSeamWeight_sum (hInput : HoneycombTorusParitySignInput) :
    ∑ τ : Bool × Bool, squareTorusFourSeamWeight n w hInput τ = 1 := by
  have hZ : (squareTorusPartitionFunction n w : ℂ) ≠ 0 := by
    exact_mod_cast squareTorusPartitionFunction_ne_zero n w
  unfold squareTorusFourSeamWeight
  rw [← Finset.sum_div, ← squareTorusPartitionFunction_eq_fourier_sum n w hInput]
  exact div_self hZ

/-- Each four-seam weight has modulus at most one. -/
theorem squareTorusFourSeamWeight_norm_le_one (hInput : HoneycombTorusParitySignInput)
    (τ : Bool × Bool) : ‖squareTorusFourSeamWeight n w hInput τ‖ ≤ 1 := by
  have hZ : 0 < squareTorusPartitionFunction n w := squareTorusPartitionFunction_pos n w
  have hcoeff : ‖((torusParityFourierCoeff (squareTorusParitySectorSign n hInput)
      (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ)‖ ≤ 1 := by
    have h := torusParityFourierCoeff_abs_le_one (squareTorusParitySectorSign n hInput)
      (squareTorusParitySectorSign_unit n hInput) (squareTorusBoolPairParityEquiv τ)
    rw [Complex.norm_ratCast]
    exact_mod_cast h
  have hdet := squareTorusTwistedKasteleynMatrix_det_norm_le_partitionFunction n w τ.1 τ.2
  unfold squareTorusFourSeamWeight
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ,
    div_le_one hZ]
  calc
    _ ≤ 1 * ‖Matrix.det (squareTorusSeamKasteleynMatrix n w τ)‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hdet

variable {n w} in
/-- **Four-seam pattern formula.** Assume the torus parity-sign input and that all four
seam-twisted Kasteleyn matrices are invertible. For an injective family of rows `q` and targets
`c`, the free torus probability of the matchings sending each `q i` to `c i` is the combination,
with the weights `squareTorusFourSeamWeight`, of the pattern terms
`∏ i, K_τ (q i) (c i) * det [K_τ⁻¹ (c j) (q i)]`. -/
theorem squareTorusPatternProbability_eq_fourSeam (hInput : HoneycombTorusParitySignInput)
    (hdet : ∀ τ : Bool × Bool, IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)))
    {k : ℕ} {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        (freeSquareTorusPMF n w M).toReal : ℝ)) : ℂ) =
      ∑ τ : Bool × Bool, squareTorusFourSeamWeight n w hInput τ *
        ((∏ i, squareTorusSeamKasteleynMatrix n w τ (q i) (c i)) *
          Matrix.det (Matrix.of fun i j =>
            (squareTorusSeamKasteleynMatrix n w τ)⁻¹ (c j) (q i))) := by
  have hZ : (squareTorusPartitionFunction n w : ℂ) ≠ 0 := by
    exact_mod_cast squareTorusPartitionFunction_ne_zero n w
  have hratio : (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        (freeSquareTorusPMF n w M).toReal : ℝ)) : ℂ) =
      (∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        (squareTorusMatchingWeight w M : ℂ)) / (squareTorusPartitionFunction n w : ℂ) := by
    rw [Finset.sum_div, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    rw [freeSquareTorusPMF_toReal_eq_weight_div, Complex.ofReal_div]
  rw [hratio, squareTorusPatternWeight_eq_fourier_sum n w hInput hq c, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro τ _
  rw [det_patternRowMatrix_eq_transpose _ (hdet τ) hq c]
  unfold squareTorusFourSeamWeight
  ring

end TiltedIsing.Impl.Dimers

end
