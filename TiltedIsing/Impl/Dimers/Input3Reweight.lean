-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3SeamSign
public import TiltedIsing.Impl.Dimers.Input2FourSeam

import Mathlib.Tactic

/-!
# The positive reweighting of the free torus law that discards one seam

This module is step (2) of the proof of the free liquid law existence input. Let `P` be the free torus law on the square torus of side `N = n + 3`
and `s` the sign of the black-to-white permutation, which is the explicit sign
`squareTorusExplicitSign` of the seam parity class (`Input3SeamSign`). Fourier inversion on the
four parity classes writes `P = ∑_τ μ_τ` with the four signed seam measures
`μ_τ = c_τ s χ_τ P` (`squareTorusSeamMass`), where `c_τ` is the Fourier coefficient of `s` and
`χ_τ` the seam character, and `μ_τ` has total mass `c_τ det K_τ / Z` (`K_τ` the Kasteleyn matrix of
the seam, `Z` the partition function). Discarding the seam `β` gives the measure
`R = (1 - c_β s χ_β) P = ∑_{τ ≠ β} μ_τ` (`squareTorusReweightedMass`). Since `|c_β| = 1/2` and
`|s χ_β| = 1`, one has `P/2 ≤ R ≤ 3P/2` pointwise, whence `R` has total mass in `[1/2, 3/2]`,
`Q = R / R(1)` is a probability and `P ≤ 3 Q` (`squareTorusReweightedProb`). For pattern events,
`Q` is given by the three retained pattern determinants
(`squareTorusReweightedProb_pattern_eq`), which is the form step (3) consumes.

The four-seam Fourier formula is
that of Cohn, Kenyon, Propp, A variational principle for domino tilings, 2001
(arXiv:math/0008220), as in `Input2FourSeam`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

section Definitions

variable (n : ℕ) (w : LiquidHoneycombWeights)

/-- The Fourier coefficient of the explicit sign at the seam `τ`, as a real number. Its modulus is
`1/2` (`abs_squareTorusSeamCoeff`). -/
noncomputable def squareTorusSeamCoeff (τ : Bool × Bool) : ℝ :=
  ((torusParityFourierCoeff (squareTorusExplicitSign n) (squareTorusBoolPairParityEquiv τ) : ℚ) :
    ℝ)

/-- The seam character `χ_τ` of the seam parity class of a matching, as a real number. -/
noncomputable def squareTorusSeamCharacter (τ : Bool × Bool)
    (M : SquareTorusOrientationMatching n) : ℝ :=
  ((torusParityCharacter (squareTorusBoolPairParityEquiv τ) (squareTorusSeamParity n M) : ℤ) : ℝ)

/-- The signed seam measure `μ_τ = c_τ s χ_τ P` of the free torus law `P`. -/
noncomputable def squareTorusSeamMass (τ : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    ℝ :=
  squareTorusSeamCoeff n τ * ((squareTorusPermutationSign n M : ℤ) : ℝ) *
    squareTorusSeamCharacter n τ M * (freeSquareTorusPMF n w M).toReal

/-- The weight `λ_τ = c_τ det K_τ / Z` of the seam `τ`: the total mass of its signed seam
measure (`sum_squareTorusSeamMass`). -/
noncomputable def squareTorusSeamWeight (τ : Bool × Bool) : ℂ :=
  (squareTorusSeamCoeff n τ : ℂ) * Matrix.det (squareTorusSeamKasteleynMatrix n w τ) /
    (squareTorusPartitionFunction n w : ℂ)

/-- The density `1 - c_β s χ_β` of the reweighting that discards the seam `β`. -/
noncomputable def squareTorusReweightFactor (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) : ℝ :=
  1 - squareTorusSeamCoeff n β * ((squareTorusPermutationSign n M : ℤ) : ℝ) *
    squareTorusSeamCharacter n β M

/-- The positive finite measure `R = (1 - c_β s χ_β) P` obtained by discarding the seam `β`. -/
noncomputable def squareTorusReweightedMass (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) : ℝ :=
  squareTorusReweightFactor n β M * (freeSquareTorusPMF n w M).toReal

/-- The total mass `R(1)` of the reweighted measure. -/
noncomputable def squareTorusReweightedTotal (β : Bool × Bool) : ℝ :=
  ∑ M : SquareTorusOrientationMatching n, squareTorusReweightedMass n w β M

/-- The reweighted probability `Q = R / R(1)`. -/
noncomputable def squareTorusReweightedProb (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) : ℝ :=
  squareTorusReweightedMass n w β M / squareTorusReweightedTotal n w β

end Definitions

section Basic

variable (n : ℕ) (w : LiquidHoneycombWeights)

theorem abs_squareTorusSeamCoeff (τ : Bool × Bool) : |squareTorusSeamCoeff n τ| = 1 / 2 := by
  unfold squareTorusSeamCoeff
  rw [← Rat.cast_abs, abs_torusParityFourierCoeff_squareTorusExplicitSign]
  norm_num

theorem abs_squareTorusSeamCharacter (τ : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    |squareTorusSeamCharacter n τ M| = 1 := by
  unfold squareTorusSeamCharacter
  rcases torusParityCharacter_unit (squareTorusBoolPairParityEquiv τ) (squareTorusSeamParity n M)
    with h | h <;> rw [h] <;> norm_num

theorem squareTorusPermutationSign_real_mul_self (M : SquareTorusOrientationMatching n) :
    ((squareTorusPermutationSign n M : ℤ) : ℝ) * ((squareTorusPermutationSign n M : ℤ) : ℝ) = 1 := by
  exact_mod_cast squareTorusPermutationSign_mul_self n M

theorem abs_squareTorusPermutationSign_real (M : SquareTorusOrientationMatching n) :
    |((squareTorusPermutationSign n M : ℤ) : ℝ)| = 1 := by
  have h := squareTorusPermutationSign_real_mul_self n M
  have h2 : |((squareTorusPermutationSign n M : ℤ) : ℝ)| ^ 2 = 1 := by rw [sq_abs, sq, h]
  nlinarith [abs_nonneg ((squareTorusPermutationSign n M : ℤ) : ℝ)]

theorem freeSquareTorusPMF_toReal_nonneg (M : SquareTorusOrientationMatching n) :
    0 ≤ (freeSquareTorusPMF n w M).toReal := ENNReal.toReal_nonneg

/-- The free torus masses sum to one. -/
theorem sum_freeSquareTorusPMF_toReal :
    ∑ M : SquareTorusOrientationMatching n, (freeSquareTorusPMF n w M).toReal = 1 := by
  have hZ := squareTorusPartitionFunction_ne_zero n w
  simp_rw [freeSquareTorusPMF_toReal_eq_weight_div]
  rw [← Finset.sum_div]
  exact div_self hZ

/-- **Fourier inversion, pointwise.** The free torus mass of every matching is the sum of the four
signed seam measures. -/
theorem sum_squareTorusSeamMass (M : SquareTorusOrientationMatching n) :
    ∑ τ : Bool × Bool, squareTorusSeamMass n w τ M = (freeSquareTorusPMF n w M).toReal := by
  have hQ := squareTorusPermutationSign_eq_sum_character n M
  have hR : ((squareTorusPermutationSign n M : ℤ) : ℝ) =
      ∑ h : TorusParityClass,
        ((torusParityFourierCoeff (squareTorusExplicitSign n) h : ℚ) : ℝ) *
          ((torusParityCharacter h (squareTorusSeamParity n M) : ℤ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hQ
    simpa [Rat.cast_sum, Rat.cast_mul] using this
  have hB : ∑ τ : Bool × Bool, squareTorusSeamCoeff n τ * squareTorusSeamCharacter n τ M =
      ((squareTorusPermutationSign n M : ℤ) : ℝ) := by
    rw [hR]
    exact Equiv.sum_comp squareTorusBoolPairParityEquiv (fun h : TorusParityClass =>
      ((torusParityFourierCoeff (squareTorusExplicitSign n) h : ℚ) : ℝ) *
        ((torusParityCharacter h (squareTorusSeamParity n M) : ℤ) : ℝ))
  have hsq := squareTorusPermutationSign_real_mul_self n M
  calc ∑ τ : Bool × Bool, squareTorusSeamMass n w τ M
      = (∑ τ : Bool × Bool, squareTorusSeamCoeff n τ * squareTorusSeamCharacter n τ M) *
          ((squareTorusPermutationSign n M : ℤ) : ℝ) * (freeSquareTorusPMF n w M).toReal := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        unfold squareTorusSeamMass
        ring
    _ = (freeSquareTorusPMF n w M).toReal := by
        rw [hB, hsq, one_mul]

/-- The reweighting density takes values in `[1/2, 3/2]`. -/
theorem squareTorusReweightFactor_mem (β : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    1 / 2 ≤ squareTorusReweightFactor n β M ∧ squareTorusReweightFactor n β M ≤ 3 / 2 := by
  have habs : |squareTorusSeamCoeff n β * ((squareTorusPermutationSign n M : ℤ) : ℝ) *
      squareTorusSeamCharacter n β M| = 1 / 2 := by
    rw [abs_mul, abs_mul, abs_squareTorusSeamCoeff, abs_squareTorusPermutationSign_real,
      abs_squareTorusSeamCharacter]
    norm_num
  unfold squareTorusReweightFactor
  have := abs_le.mp habs.le
  constructor <;> linarith [this.1, this.2]

/-- **The positive reweighting, lower bound.** `P / 2 ≤ R` pointwise. -/
theorem half_mul_le_squareTorusReweightedMass (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) :
    (1 / 2 : ℝ) * (freeSquareTorusPMF n w M).toReal ≤ squareTorusReweightedMass n w β M :=
  mul_le_mul_of_nonneg_right (squareTorusReweightFactor_mem n β M).1
    (freeSquareTorusPMF_toReal_nonneg n w M)

/-- **The positive reweighting, upper bound.** `R ≤ 3 P / 2` pointwise. -/
theorem squareTorusReweightedMass_le (β : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    squareTorusReweightedMass n w β M ≤ (3 / 2 : ℝ) * (freeSquareTorusPMF n w M).toReal :=
  mul_le_mul_of_nonneg_right (squareTorusReweightFactor_mem n β M).2
    (freeSquareTorusPMF_toReal_nonneg n w M)

theorem squareTorusReweightedMass_nonneg (β : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    0 ≤ squareTorusReweightedMass n w β M :=
  (mul_nonneg (by norm_num) (freeSquareTorusPMF_toReal_nonneg n w M)).trans
    (half_mul_le_squareTorusReweightedMass n w β M)

/-- **Fourier inversion as the sum of the three retained seam measures.** Discarding the seam `β`
from the decomposition of `P` into four signed seam measures leaves `R`. -/
theorem squareTorusReweightedMass_eq_sum_erase (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) :
    squareTorusReweightedMass n w β M =
      ∑ τ ∈ Finset.univ.erase β, squareTorusSeamMass n w τ M := by
  have h := sum_squareTorusSeamMass n w M
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)] at h
  have hβ : squareTorusSeamMass n w β M =
      squareTorusSeamCoeff n β * ((squareTorusPermutationSign n M : ℤ) : ℝ) *
        squareTorusSeamCharacter n β M * (freeSquareTorusPMF n w M).toReal := rfl
  unfold squareTorusReweightedMass squareTorusReweightFactor
  rw [hβ] at h
  linarith

/-- Exactly three seams are retained. -/
theorem card_univ_erase_seam (β : Bool × Bool) : (Finset.univ.erase β).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ β)]
  simp

/-- The total mass of the reweighted measure lies in `[1/2, 3/2]`. -/
theorem squareTorusReweightedTotal_mem (β : Bool × Bool) :
    1 / 2 ≤ squareTorusReweightedTotal n w β ∧ squareTorusReweightedTotal n w β ≤ 3 / 2 := by
  have h1 := sum_freeSquareTorusPMF_toReal n w
  constructor
  · calc (1 / 2 : ℝ) = (1 / 2) * ∑ M : SquareTorusOrientationMatching n,
          (freeSquareTorusPMF n w M).toReal := by rw [h1]; ring
      _ = ∑ M : SquareTorusOrientationMatching n,
          (1 / 2 : ℝ) * (freeSquareTorusPMF n w M).toReal := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun M _ => half_mul_le_squareTorusReweightedMass n w β M
  · calc squareTorusReweightedTotal n w β
        ≤ ∑ M : SquareTorusOrientationMatching n, (3 / 2 : ℝ) * (freeSquareTorusPMF n w M).toReal :=
          Finset.sum_le_sum fun M _ => squareTorusReweightedMass_le n w β M
      _ = 3 / 2 := by rw [← Finset.mul_sum, h1]; ring

theorem squareTorusReweightedTotal_pos (β : Bool × Bool) :
    0 < squareTorusReweightedTotal n w β :=
  lt_of_lt_of_le (by norm_num) (squareTorusReweightedTotal_mem n w β).1

/-- The total mass is the sum of the total masses of the three retained seam measures. -/
theorem squareTorusReweightedTotal_eq_sum_erase (β : Bool × Bool) :
    squareTorusReweightedTotal n w β =
      ∑ τ ∈ Finset.univ.erase β, ∑ M : SquareTorusOrientationMatching n,
        squareTorusSeamMass n w τ M := by
  unfold squareTorusReweightedTotal
  simp_rw [squareTorusReweightedMass_eq_sum_erase]
  exact Finset.sum_comm

/-- **`Q` is a probability on the matchings.** -/
theorem squareTorusReweightedProb_nonneg (β : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    0 ≤ squareTorusReweightedProb n w β M :=
  div_nonneg (squareTorusReweightedMass_nonneg n w β M)
    (squareTorusReweightedTotal_pos n w β).le

theorem sum_squareTorusReweightedProb (β : Bool × Bool) :
    ∑ M : SquareTorusOrientationMatching n, squareTorusReweightedProb n w β M = 1 := by
  unfold squareTorusReweightedProb
  rw [← Finset.sum_div]
  exact div_self (squareTorusReweightedTotal_pos n w β).ne'

/-- **`P ≤ 3 Q` pointwise.** -/
theorem freeSquareTorusPMF_toReal_le_three_mul_reweightedProb (β : Bool × Bool)
    (M : SquareTorusOrientationMatching n) :
    (freeSquareTorusPMF n w M).toReal ≤ 3 * squareTorusReweightedProb n w β M := by
  have hT := squareTorusReweightedTotal_mem n w β
  have hpos := squareTorusReweightedTotal_pos n w β
  unfold squareTorusReweightedProb
  rw [mul_div_assoc', le_div_iff₀ hpos]
  have h1 := half_mul_le_squareTorusReweightedMass n w β M
  have h0 := freeSquareTorusPMF_toReal_nonneg n w M
  nlinarith [mul_le_mul_of_nonneg_left hT.2 h0]

/-- **The comparison of expectations used by the variance argument.** For every nonnegative
function `f` of the matching, `E_P f ≤ 3 E_Q f`. -/
theorem sum_freeSquareTorusPMF_mul_le_three_mul_reweightedProb (β : Bool × Bool)
    (f : SquareTorusOrientationMatching n → ℝ) (hf : ∀ M, 0 ≤ f M) :
    ∑ M : SquareTorusOrientationMatching n, (freeSquareTorusPMF n w M).toReal * f M ≤
      3 * ∑ M : SquareTorusOrientationMatching n, squareTorusReweightedProb n w β M * f M := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (freeSquareTorusPMF_toReal_le_three_mul_reweightedProb n w β M)
    (hf M)

end Basic

section Patterns

variable (n : ℕ) (w : LiquidHoneycombWeights)

theorem squareTorusBoolPairParityEquiv_eq (τ : Bool × Bool) :
    squareTorusBoolPairParityEquiv τ = squareTorusTwistParityClass τ.1 τ.2 := rfl

/-- The signed seam measure in complex form, with the signed seam-character summand of
`squareTorusTwistedPatternMatrix_det_eq_signedSeamCharacterSum`. -/
theorem squareTorusSeamMass_complex (τ : Bool × Bool) (M : SquareTorusOrientationMatching n) :
    ((squareTorusSeamMass n w τ M : ℝ) : ℂ) =
      (squareTorusSeamCoeff n τ : ℂ) *
        (((squareTorusPermutationSign n M : ℤ) : ℂ) * (squareTorusMatchingWeight w M : ℂ) *
          (torusParityCharacter (squareTorusTwistParityClass τ.1 τ.2)
            (squareTorusSeamParity n M) : ℂ)) / (squareTorusPartitionFunction n w : ℂ) := by
  unfold squareTorusSeamMass squareTorusSeamCharacter
  rw [freeSquareTorusPMF_toReal_eq_weight_div, ← squareTorusBoolPairParityEquiv_eq]
  push_cast
  ring

/-- **Pattern masses of a signed seam measure.** For a pattern `(q, c)` with injective rows, the
signed seam measure of the matchings realizing the pattern is `c_τ` times the pattern determinant
of `K_τ`, divided by the partition function. -/
theorem squareTorusSeamMass_pattern_sum (τ : Bool × Bool) {k : ℕ}
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusSeamMass n w τ M : ℝ)) : ℂ) =
      (squareTorusSeamCoeff n τ : ℂ) *
        Matrix.det (patternRowMatrix (squareTorusSeamKasteleynMatrix n w τ) q c) /
          (squareTorusPartitionFunction n w : ℂ) := by
  have hdet := squareTorusTwistedPatternMatrix_det_eq_signedSeamCharacterSum n w τ.1 τ.2 hq c
  change _ = (squareTorusSeamCoeff n τ : ℂ) * Matrix.det (patternRowMatrix
    (squareTorusTwistedKasteleynMatrix n w (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))
    q c) / _
  rw [hdet, Complex.ofReal_sum]
  simp_rw [squareTorusSeamMass_complex, ← Finset.sum_div, ← Finset.mul_sum]

/-- **Total mass of a signed seam measure**: `c_τ det K_τ / Z`, the seam weight. -/
theorem sum_squareTorusSeamMass_complex (τ : Bool × Bool) :
    ((∑ M : SquareTorusOrientationMatching n, squareTorusSeamMass n w τ M : ℝ) : ℂ) =
      squareTorusSeamWeight n w τ := by
  have h := squareTorusSeamMass_pattern_sum n w τ (q := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  rw [patternRowMatrix_zero] at h
  have hf : (Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
      ∀ i : Fin 0, squareTorusOrientationMatchingPerm M ((fun i : Fin 0 => i.elim0) i) =
        (fun i : Fin 0 => i.elim0) i)) = Finset.univ := by
    ext M
    simp
  rw [hf] at h
  rw [h]
  rfl

/-- **The four seam weights sum to one**, as `∑_τ λ_τ = ∑_M P (M) = 1`; compare
`squareTorusFourSeamWeight_sum`, which has the coefficients of the chosen sector signs. -/
theorem sum_squareTorusSeamWeight : ∑ τ : Bool × Bool, squareTorusSeamWeight n w τ = 1 := by
  have h : ((∑ τ : Bool × Bool, ∑ M : SquareTorusOrientationMatching n,
      squareTorusSeamMass n w τ M : ℝ) : ℂ) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [sum_squareTorusSeamMass]
    rw [sum_freeSquareTorusPMF_toReal]
    simp
  rw [Complex.ofReal_sum] at h
  simpa only [sum_squareTorusSeamMass_complex] using h

/-- The seam weights have modulus at most `1/2`. -/
theorem norm_squareTorusSeamWeight_le (τ : Bool × Bool) :
    ‖squareTorusSeamWeight n w τ‖ ≤ 1 / 2 := by
  have hZ : 0 < squareTorusPartitionFunction n w := squareTorusPartitionFunction_pos n w
  have hdet := squareTorusTwistedKasteleynMatrix_det_norm_le_partitionFunction n w τ.1 τ.2
  unfold squareTorusSeamWeight
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_squareTorusSeamCoeff, abs_of_pos hZ, div_le_iff₀ hZ]
  have : ‖Matrix.det (squareTorusSeamKasteleynMatrix n w τ)‖ ≤ squareTorusPartitionFunction n w :=
    hdet
  nlinarith [norm_nonneg (Matrix.det (squareTorusSeamKasteleynMatrix n w τ))]

/-- The total mass of the reweighted measure is the sum of the three retained seam weights. -/
theorem squareTorusReweightedTotal_complex (β : Bool × Bool) :
    ((squareTorusReweightedTotal n w β : ℝ) : ℂ) =
      ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ := by
  rw [squareTorusReweightedTotal_eq_sum_erase, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun τ _ => sum_squareTorusSeamMass_complex n w τ

/-- **Pattern masses of the reweighted measure `R`.** -/
theorem squareTorusReweightedMass_pattern_sum (β : Bool × Bool) {k : ℕ}
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusReweightedMass n w β M : ℝ)) : ℂ) =
      ∑ τ ∈ Finset.univ.erase β,
        (squareTorusSeamCoeff n τ : ℂ) *
          Matrix.det (patternRowMatrix (squareTorusSeamKasteleynMatrix n w τ) q c) /
            (squareTorusPartitionFunction n w : ℂ) := by
  simp_rw [squareTorusReweightedMass_eq_sum_erase]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun τ _ => squareTorusSeamMass_pattern_sum n w τ hq c

/-- **The reweighted law of a pattern, through the three retained pattern determinants.** For a
pattern `(q, c)` with injective rows, the `Q`-probability of the matchings realizing the pattern is
the ratio of the sum over the retained seams `τ ≠ β` of `c_τ det (pattern matrix of K_τ)` to the sum
of `c_τ det K_τ`. -/
theorem squareTorusReweightedProb_pattern (β : Bool × Bool) {k : ℕ}
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusReweightedProb n w β M : ℝ)) : ℂ) =
      (∑ τ ∈ Finset.univ.erase β, (squareTorusSeamCoeff n τ : ℂ) *
          Matrix.det (patternRowMatrix (squareTorusSeamKasteleynMatrix n w τ) q c)) /
        ∑ τ ∈ Finset.univ.erase β, (squareTorusSeamCoeff n τ : ℂ) *
          Matrix.det (squareTorusSeamKasteleynMatrix n w τ) := by
  have hZ : (squareTorusPartitionFunction n w : ℂ) ≠ 0 := by
    exact_mod_cast squareTorusPartitionFunction_ne_zero n w
  have hT : ((squareTorusReweightedTotal n w β : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (squareTorusReweightedTotal_pos n w β).ne'
  have hnum := squareTorusReweightedMass_pattern_sum n w β hq c
  have hden := squareTorusReweightedTotal_complex n w β
  simp only [squareTorusSeamWeight] at hden
  have hsum : (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusReweightedProb n w β M : ℝ)) : ℂ) =
      (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusReweightedMass n w β M : ℝ)) : ℂ) /
        ((squareTorusReweightedTotal n w β : ℝ) : ℂ) := by
    unfold squareTorusReweightedProb
    rw [← Finset.sum_div, Complex.ofReal_div]
  rw [hsum, hnum, hden, ← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ hZ]

/-- **The reweighted law of a pattern, through the pattern terms.** If the Kasteleyn matrices of
all retained seams are invertible, the `Q`-probability of the matchings realizing the pattern is
the combination, with the seam weights `λ_τ = c_τ det K_τ / Z` of the retained seams, of the pattern
terms `∏ i, K_τ (q i) (c i) * det [K_τ⁻¹ (c j) (q i)]` of
`squareTorusPatternProbability_eq_fourSeam`, divided by the sum of these retained weights. -/
theorem squareTorusReweightedProb_pattern_eq (β : Bool × Bool)
    (hdet : ∀ τ : Bool × Bool, τ ≠ β →
      IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)))
    {k : ℕ} {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (((∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        squareTorusReweightedProb n w β M : ℝ)) : ℂ) =
      (∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ *
          ((∏ i, squareTorusSeamKasteleynMatrix n w τ (q i) (c i)) *
            Matrix.det (Matrix.of fun i j =>
              (squareTorusSeamKasteleynMatrix n w τ)⁻¹ (c j) (q i)))) /
        ∑ τ ∈ Finset.univ.erase β, squareTorusSeamWeight n w τ := by
  have hZ : (squareTorusPartitionFunction n w : ℂ) ≠ 0 := by
    exact_mod_cast squareTorusPartitionFunction_ne_zero n w
  rw [squareTorusReweightedProb_pattern n w β hq c]
  rw [← div_div_div_cancel_right₀ hZ (∑ τ ∈ Finset.univ.erase β, _)]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [det_patternRowMatrix_eq_transpose _ (hdet τ (Finset.ne_of_mem_erase hτ)) hq c]
    unfold squareTorusSeamWeight
    ring
  · rw [Finset.sum_div]
    rfl

end Patterns


end TiltedIsing.Impl.Dimers

end
