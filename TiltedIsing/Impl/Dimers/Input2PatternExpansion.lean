-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2RankUpdate
public import TiltedIsing.Impl.Dimers.TorusPressureDeterminant
public import TiltedIsing.Impl.Dimers.TorusPressureParity

import Mathlib.Tactic

/-!
# Pattern-restricted signed expansion of the twisted Kasteleyn determinant

This module is stage A of the proof of the weighted bulk local statistics input. Replacing the
rows `q i` of the twisted Kasteleyn matrix `K_τ` by `K_τ (q i) (c i)` times the unit row at
`c i` (see `patternRowMatrix`) restricts the signed expansion of `det K_τ` to those matchings
whose permutation sends `q i` to `c i`. This is the pattern version of the expansion of Kasteleyn,
The statistics of dimers on a lattice, 1961, in the form of Kenyon–Okounkov–Sheffield, Dimers and
amoebae, 2006 (arXiv:math-ph/0311005), §3.1.2 and §4.3, and of
`squareTorusTwistedKasteleynMatrix_det_eq_matchingSum`.

The restriction is stated first for permutations, then for matchings, in the orientation form
`M.val (e.symm (q i), true) = o i` with `c i = q i + offset (o i)`, and finally with the seam
characters of the four twists. The last statement reconstructs the positive pattern weight from
the four pattern determinants under the parity-sign input.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

section Expansion

variable (n : ℕ) (w : LiquidHoneycombWeights) (α β : ℂ)

/-- A restriction of the sum over permutations to a predicate `P`, written as a sum over the
square-torus matchings whose permutation satisfies `P`. -/
theorem squareTorusDeterminantPermutationTerm_sum_ite_eq_sum_matching
    (P : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) → Prop) [DecidablePred P] :
    (∑ σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)),
        if P σ then squareTorusDeterminantPermutationTerm n w α β σ else 0) =
      ∑ M : SquareTorusOrientationMatching n,
        if P (squareTorusOrientationMatchingPerm M) then
          (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
            (squareTorusMatchingWeight w M : ℂ) *
            (∏ q, squareTorusMatchingXSeamFactor n α M q) *
            (∏ q, squareTorusMatchingYSeamFactor n β M q) else 0 := by
  classical
  let Q := squareTorusPermSupported n
  let f : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) → ℂ := fun σ =>
    if P σ then squareTorusDeterminantPermutationTerm n w α β σ else 0
  let e := squareTorusSupportedPermMatchingEquiv n
  change (∑ σ, f σ) = _
  rw [← Fintype.sum_subtype_add_sum_subtype Q f]
  have hbad : (∑ σ : {σ : Equiv.Perm
      (ZMod (n + 3) × ZMod (n + 3)) // ¬ Q σ}, f σ.val) = 0 := by
    apply Fintype.sum_eq_zero
    intro σ
    simp only [f]
    split_ifs
    · exact squareTorusDeterminantPermutationTerm_eq_zero_of_not_supported
        n w α β σ.val σ.property
    · rfl
  rw [hbad, add_zero]
  apply Fintype.sum_equiv e
  intro σ
  have hperm : squareTorusOrientationMatchingPerm (e σ) = σ.val :=
    congrArg Subtype.val (e.left_inv σ)
  simp only [f]
  rw [← hperm]
  split_ifs
  · simp only [squareTorusDeterminantPermutationTerm]
    rw [squareTorusTwistedKasteleynMatrix_matchingProduct]
    ring
  · rfl

end Expansion

section Pattern

variable (n : ℕ) (w : LiquidHoneycombWeights) (α β : ℂ) {k : ℕ}

/-- **Pattern-restricted signed expansion.** For an injective family of rows `q` and targets
`c`, the determinant of the twisted Kasteleyn matrix with the rows `q i` replaced by
`K (q i) (c i)` times the unit row at `c i` is the signed matching sum of
`squareTorusTwistedKasteleynMatrix_det_eq_matchingSum`, restricted to the matchings whose row
permutation sends every `q i` to `c i`. -/
theorem squareTorusTwistedPatternMatrix_det_eq_matchingSum
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    Matrix.det (patternRowMatrix (squareTorusTwistedKasteleynMatrix n w α β) q c) =
      ∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (∏ r, squareTorusMatchingXSeamFactor n α M r) *
          (∏ r, squareTorusMatchingYSeamFactor n β M r) := by
  classical
  rw [matrix_det_eq_sum_perm_rows, Finset.sum_filter]
  have h := squareTorusDeterminantPermutationTerm_sum_ite_eq_sum_matching n w α β
    (fun σ : Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) => ∀ i, σ (q i) = c i)
  rw [← h]
  apply Finset.sum_congr rfl
  intro σ _
  rw [prod_patternRowMatrix_apply _ hq c σ]
  by_cases hσ : ∀ i, σ (q i) = c i
  · simp [hσ, squareTorusDeterminantPermutationTerm]
  · simp [hσ]

/-- The matchings of a pattern in the orientation form: the row permutation sends `q i` to
`q i + offset (o i)` exactly when the black vertex over `q i` has orientation `o i`. -/
theorem squareTorusOrientationMatchingPerm_apply_eq_iff (M : SquareTorusOrientationMatching n)
    (r : ZMod (n + 3) × ZMod (n + 3)) (o : Fin 3) :
    squareTorusOrientationMatchingPerm M r = r + squareTorusFourierOffset n o ↔
      M.val ((squareTorusReflectedCoordinateEquiv n).symm r, true) = o := by
  have h := squareTorusOrientationMatchingPerm_apply n M
    ((squareTorusReflectedCoordinateEquiv n).symm r)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  constructor
  · intro h'
    exact squareTorusFourierOffset_injective n (add_left_cancel h')
  · intro h'
    rw [h']

/-- **Pattern-restricted signed expansion, orientation form.** The determinant of the twisted
Kasteleyn matrix with the rows `q i` replaced by their entries at the neighbor
`q i + offset (o i)` is the signed matching sum over the matchings with orientation `o i` at the
black vertex over `q i`, for every `i`. -/
theorem squareTorusTwistedPatternMatrix_det_eq_matchingSum_orientation
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (o : Fin k → Fin 3) :
    Matrix.det (patternRowMatrix (squareTorusTwistedKasteleynMatrix n w α β) q
        (fun i => q i + squareTorusFourierOffset n (o i))) =
      ∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, M.val ((squareTorusReflectedCoordinateEquiv n).symm (q i), true) = o i),
        (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (∏ r, squareTorusMatchingXSeamFactor n α M r) *
          (∏ r, squareTorusMatchingYSeamFactor n β M r) := by
  classical
  rw [squareTorusTwistedPatternMatrix_det_eq_matchingSum n w α β hq]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun i => squareTorusOrientationMatchingPerm_apply_eq_iff n M (q i) (o i)

end Pattern

section Fourier

variable (n : ℕ) (w : LiquidHoneycombWeights) {k : ℕ}

/-- **Pattern-restricted signed seam-character sum.** For the four periodic and antiperiodic
seam twists, the pattern determinant is the signed matching sum over the pattern with the
parity character of the seam counts; compare
`squareTorusTwistedDet_eq_signedSeamCharacterSum`. -/
theorem squareTorusTwistedPatternMatrix_det_eq_signedSeamCharacterSum (τ₁ τ₂ : Bool)
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    Matrix.det (patternRowMatrix (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign τ₁) (squareTorusSeamSign τ₂)) q c) =
      ∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        ((squareTorusPermutationSign n M : ℤ) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (torusParityCharacter (squareTorusTwistParityClass τ₁ τ₂)
            (squareTorusSeamParity n M) : ℂ) := by
  rw [squareTorusTwistedPatternMatrix_det_eq_matchingSum]
  · apply Finset.sum_congr rfl
    intro M _
    calc
      _ = ((squareTorusPermutationSign n M : ℤ) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          ((∏ r, squareTorusMatchingXSeamFactor n
            (squareTorusSeamSign τ₁) M r) *
           (∏ r, squareTorusMatchingYSeamFactor n
            (squareTorusSeamSign τ₂) M r)) := by
            simp only [squareTorusPermutationSign]
            ring
      _ = _ := by rw [squareTorusMatchingSeamCharacter]
  · exact hq

/-- Fourier reconstruction of a positive sub-sum of the matching weights from the four signed
seam-character sums over the same set of matchings. The only external premise is the
torus parity-sign input, through `squareTorusParitySectorSign`; compare
`squareTorusPartitionFunction_eq_fourier_sum`. -/
theorem squareTorusMatchingWeightSum_eq_fourier_sum
    (hInput : HoneycombTorusParitySignInput)
    (S : Finset (SquareTorusOrientationMatching n)) :
    (∑ M ∈ S, (squareTorusMatchingWeight w M : ℂ)) =
      ∑ τ : Bool × Bool,
        ((torusParityFourierCoeff (squareTorusParitySectorSign n hInput)
          (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
        ∑ M ∈ S, ((squareTorusPermutationSign n M : ℤ) : ℂ) *
          (squareTorusMatchingWeight w M : ℂ) *
          (torusParityCharacter (squareTorusTwistParityClass τ.1 τ.2)
            (squareTorusSeamParity n M) : ℂ) := by
  classical
  let ε := squareTorusParitySectorSign n hInput
  have hFourier (M : SquareTorusOrientationMatching n) :
      (squareTorusPermutationSign n M : ℂ) =
        ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
              (squareTorusSeamParity n M) : ℂ) := by
    have hInv := torusParityFourier_inversion ε (squareTorusSeamParity n M)
    have hInvC := congrArg (fun q : ℚ => (q : ℂ)) hInv
    have hBool : (ε (squareTorusSeamParity n M) : ℂ) =
        ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
              (squareTorusSeamParity n M) : ℂ) := by
      calc
        _ = ∑ h : TorusParityClass,
            ((torusParityFourierCoeff ε h : ℚ) : ℂ) *
              (torusParityCharacter h (squareTorusSeamParity n M) : ℂ) := by
              simpa [map_mul, map_sum] using hInvC.symm
        _ = _ := by
              symm
              exact Equiv.sum_comp squareTorusBoolPairParityEquiv (fun h =>
                ((torusParityFourierCoeff ε h : ℚ) : ℂ) *
                  (torusParityCharacter h (squareTorusSeamParity n M) : ℂ))
    rw [squareTorusPermutationSign_eq_sectorSign n hInput M]
    change (ε (squareTorusSeamParity n M) : ℂ) = _
    exact hBool
  have hsq (M : SquareTorusOrientationMatching n) :
      (squareTorusPermutationSign n M : ℂ) * (squareTorusPermutationSign n M : ℂ) = 1 := by
    have hunit : squareTorusPermutationSign n M = 1 ∨
        squareTorusPermutationSign n M = -1 := by
      rcases Int.units_eq_one_or
          (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M)) with h | h
      · left
        exact congrArg (fun u : ℤˣ => (u : ℤ)) h
      · right
        simpa [squareTorusPermutationSign] using
          congrArg (fun u : ℤˣ => (u : ℤ)) h
    rcases hunit with hunit | hunit <;> simp [hunit]
  calc
    (∑ M ∈ S, (squareTorusMatchingWeight w M : ℂ)) =
      ∑ M ∈ S, (squareTorusMatchingWeight w M : ℂ) *
        (squareTorusPermutationSign n M : ℂ) *
        (squareTorusPermutationSign n M : ℂ) := by
          apply Finset.sum_congr rfl
          intro M _
          rw [mul_assoc, hsq M, mul_one]
    _ = ∑ M ∈ S, (squareTorusMatchingWeight w M : ℂ) *
          (squareTorusPermutationSign n M : ℂ) *
          (∑ τ : Bool × Bool,
            ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
              (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
                (squareTorusSeamParity n M) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro M _
          rw [hFourier M]
    _ = ∑ τ : Bool × Bool,
          ((torusParityFourierCoeff ε (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
            ∑ M ∈ S,
              (squareTorusPermutationSign n M : ℂ) *
                (squareTorusMatchingWeight w M : ℂ) *
                (torusParityCharacter (squareTorusBoolPairParityEquiv τ)
                  (squareTorusSeamParity n M) : ℂ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro τ _
          apply Finset.sum_congr rfl
          intro M _
          ring
    _ = _ := rfl

/-- **Four-seam pattern identity, signed form.** Under the torus parity-sign input,
the positive weight of the matchings containing the pattern (that is, sending each `q i` to
`c i`) is the Fourier combination, with the coefficients of
`squareTorusPartitionFunction_eq_fourier_sum`, of the four pattern determinants. -/
theorem squareTorusPatternWeight_eq_fourier_sum (hInput : HoneycombTorusParitySignInput)
    {q : Fin k → ZMod (n + 3) × ZMod (n + 3)} (hq : Function.Injective q)
    (c : Fin k → ZMod (n + 3) × ZMod (n + 3)) :
    (∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (q i) = c i),
        (squareTorusMatchingWeight w M : ℂ)) =
      ∑ τ : Bool × Bool,
        ((torusParityFourierCoeff (squareTorusParitySectorSign n hInput)
          (squareTorusBoolPairParityEquiv τ) : ℚ) : ℂ) *
        Matrix.det (patternRowMatrix (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2)) q c) := by
  rw [squareTorusMatchingWeightSum_eq_fourier_sum n w hInput]
  apply Finset.sum_congr rfl
  intro τ _
  rw [squareTorusTwistedPatternMatrix_det_eq_signedSeamCharacterSum n w τ.1 τ.2 hq c]

end Fourier

end TiltedIsing.Impl.Dimers

end
