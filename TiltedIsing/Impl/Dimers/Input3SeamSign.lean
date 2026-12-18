-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureParity
public import TiltedIsing.Impl.HoneycombParity.LatticeBasis

import TiltedIsing.Impl.HoneycombParity.SignFormula
import Mathlib.Tactic

/-!
# The explicit sign of a square-torus matching, and its four Fourier coefficients

This module is step (1), first half, of the proof of the free liquid law existence input. For the square honeycomb torus of side `N = n + 3` let
`x` and `y` be the two seam-crossing counts of a matching `M`
(`squareTorusXSeamCount`, `squareTorusYSeamCount`). The sign of the black-to-white permutation is
`(-1) ^ ((N - 1) * (x + y) + x * y)`: it is the specialisation of the sign formula of
`HoneycombParity.signFormulaStatement` (Kenyon, Lectures on dimers, 2009, arXiv:0910.3129, §4.2,
Lemma 5, as formalised in `Impl/HoneycombParity`) to the skew basis `(N, 0)`, `(N, N)`, for which
`r = x + y` and `b = -y`.

Using this explicit sign on all four parity classes, in place of the chosen class representatives
`squareTorusParitySectorSign` (which is `1` on an empty class), all four Fourier coefficients of
the sign on the parity classes have modulus `1/2`, for both parities of `N`. This is what makes
the reweighting of `Input3Reweight` positive.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The black-to-white permutation of a square-torus matching has the same sign as the
permutation of the underlying honeycomb torus matching (conjugation by the reflected coordinate
equivalence). -/
theorem sign_squareTorusOrientationMatchingPerm_eq_sign_torusMatchingPerm (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    letI := squareHoneycombTorusFintype n
    Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) =
      Equiv.Perm.sign (torusMatchingPerm M.toTorus) := by
  let _ := squareHoneycombTorusFintype n
  simp [squareTorusOrientationMatchingPerm]

/-- The diagonal period `(N, N)` lies in the period lattice of the square torus. -/
theorem squareHoneycombDiagonal_mem_period (n : ℕ) :
    ((((n + 3 : ℕ) : ℤ), ((n + 3 : ℕ) : ℤ)) : HexCoord) ∈ squareHoneycombPeriod n := by
  apply AddMonoidHom.mem_ker.mpr
  ext <;> simp [squareTorusResidue]
    <;> exact_mod_cast (show ((n + 3 : ℕ) : ZMod (n + 3)) = 0 by simp)

/-- The skew basis data `(d, k, u) = (N, N, (N, 0))` of the square period lattice. -/
theorem isSkewBasis_squareHoneycombPeriod (n : ℕ) :
    TiltedIsing.Impl.HoneycombParity.IsSkewBasis (squareHoneycombPeriod n) (n + 2 + 1) (n + 3)
      (((n + 3 : ℕ) : ℤ), 0) := by
  refine ⟨by omega, by omega, (squareHoneycombPeriodXGenerator n).2,
    squareHoneycombDiagonal_mem_period n, ?_, ?_⟩
  · simp [TiltedIsing.Impl.HoneycombParity.skew]
    ring
  · intro t ht
    obtain ⟨a, b, hab⟩ := squareHoneycombPeriod_coordinates n t ht
    refine ⟨a - b, b, ?_⟩
    rw [hab]
    ext <;> simp <;> ring

/-- **The sign formula in the seam counts.** With `x`, `y` the two seam-crossing counts, the sign
of the black-to-white permutation is `(-1) ^ ((x + y) (n + 2) + (x + y + 1) y)`. -/
theorem sign_squareTorusOrientationMatchingPerm_eq (n : ℕ) (M : SquareTorusOrientationMatching n) :
    Equiv.Perm.sign (squareTorusOrientationMatchingPerm M) =
      (-1 : ℤˣ) ^ ((squareTorusXSeamCount n M + squareTorusYSeamCount n M) * (n + 2) +
        (squareTorusXSeamCount n M + squareTorusYSeamCount n M + 1) *
          squareTorusYSeamCount n M) := by
  let _ := squareHoneycombTorusFintype n
  rw [sign_squareTorusOrientationMatchingPerm_eq_sign_torusMatchingPerm]
  have h := TiltedIsing.Impl.HoneycombParity.signFormulaStatement (squareHoneycombPeriod n)
    (squareHoneycombNeighbor_injective n) M.toTorus (n + 2) (n + 3) (((n + 3 : ℕ) : ℤ), 0)
    (isSkewBasis_squareHoneycombPeriod n)
  rw [h]
  have hx := squareTorusXSeamCount_eq_neg_heightPeriodY n M
  have hy := squareTorusYSeamCount_eq_neg_heightPeriodX n M
  have hsum : TiltedIsing.Impl.Lozenge.matchingHeight
      (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n))
      (((n + 3 : ℕ) : ℤ), ((n + 3 : ℕ) : ℤ)) =
      squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) +
        squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n) := by
    have hc : (⟨(((n + 3 : ℕ) : ℤ), ((n + 3 : ℕ) : ℤ)), squareHoneycombDiagonal_mem_period n⟩ :
        squareHoneycombPeriod n) =
        squareHoneycombPeriodXGenerator n + squareHoneycombPeriodYGenerator n :=
      Subtype.ext (by simp [squareHoneycombPeriodXGenerator, squareHoneycombPeriodYGenerator,
        Prod.mk_add_mk])
    rw [← map_add, ← hc]
    rfl
  have hu : TiltedIsing.Impl.Lozenge.matchingHeight
      (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n))
      (((n + 3 : ℕ) : ℤ), 0) =
      squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) := rfl
  simp only [TiltedIsing.Impl.HoneycombParity.diagDrop, hsum, hu]
  have e1 : (-(squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n) +
      squareTorusHeightPeriodHom n M (squareHoneycombPeriodYGenerator n))).toNat =
      squareTorusXSeamCount n M + squareTorusYSeamCount n M := by omega
  have e2 : (squareTorusHeightPeriodHom n M (squareHoneycombPeriodXGenerator n)).natAbs =
      squareTorusYSeamCount n M := by omega
  rw [e1, e2]

/-- The parity of a natural number, as an element of `Fin 2`, is its remainder modulo two. -/
theorem torusIntegerParity_natCast_val (x : ℕ) :
    (torusIntegerParity (x : ℤ)).val = x % 2 := by
  unfold torusIntegerParity
  by_cases h : Even (x : ℤ)
  · have hx : Even x := by exact_mod_cast h
    rw [Nat.even_iff] at hx
    simp [h, hx]
  · have hx : ¬ Even x := by exact_mod_cast h
    rw [Nat.even_iff] at hx
    simp [h, Nat.mod_two_ne_zero.mp hx]

/-- **The explicit sign on the parity classes.** For `h = (a, b)` it is
`(-1) ^ ((a + b) (n + 2) + (a + b + 1) b)`, which equals `(-1) ^ ((N - 1) (a + b) + a b)`
(`squareTorusExplicitSign_eq`) for the side `N = n + 3`. -/
noncomputable def squareTorusExplicitSign (n : ℕ) (h : TorusParityClass) : ℤ :=
  (-1 : ℤ) ^ ((h.1.val + h.2.val) * (n + 2) + (h.1.val + h.2.val + 1) * h.2.val)

/-- The closed form `s (a, b) = (-1) ^ ((N - 1) (a + b) + a b)` of the explicit sign. -/
theorem squareTorusExplicitSign_eq (n : ℕ) (h : TorusParityClass) :
    squareTorusExplicitSign n h =
      (-1 : ℤ) ^ ((n + 2) * (h.1.val + h.2.val) + h.1.val * h.2.val) := by
  rcases h with ⟨a, b⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;>
  fin_cases a <;> fin_cases b <;>
    norm_num [squareTorusExplicitSign, pow_add, pow_mul]

/-- The explicit sign takes the values `±1`. -/
theorem squareTorusExplicitSign_eq_one_or_neg_one (n : ℕ) (h : TorusParityClass) :
    squareTorusExplicitSign n h = 1 ∨ squareTorusExplicitSign n h = -1 := by
  unfold squareTorusExplicitSign
  exact neg_one_pow_eq_or ℤ _

/-- **The sign of every matching is the explicit sign of its seam parity class.** -/
theorem squareTorusPermutationSign_eq_explicitSign (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    squareTorusPermutationSign n M = squareTorusExplicitSign n (squareTorusSeamParity n M) := by
  have h := sign_squareTorusOrientationMatchingPerm_eq n M
  unfold squareTorusPermutationSign squareTorusExplicitSign squareTorusSeamParity
  rw [h]
  simp only [torusIntegerParity_natCast_val]
  have := TiltedIsing.Impl.HoneycombParity.neg_one_pow_exponent_congr
    (squareTorusXSeamCount n M + squareTorusYSeamCount n M)
    ((squareTorusXSeamCount n M % 2) + (squareTorusYSeamCount n M % 2))
    (squareTorusYSeamCount n M) (squareTorusYSeamCount n M % 2) (n + 2) (by omega) (by omega)
  rw [this]
  simp

/-- **All four Fourier coefficients of the explicit sign have modulus `1/2`**, for every side
`n + 3` and every parity class `τ`. -/
theorem abs_torusParityFourierCoeff_squareTorusExplicitSign (n : ℕ) (τ : TorusParityClass) :
    |torusParityFourierCoeff (squareTorusExplicitSign n) τ| = 1 / 2 := by
  rcases τ with ⟨a, b⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;>
  fin_cases a <;> fin_cases b <;>
    norm_num [torusParityFourierCoeff, torusParityCharacter, squareTorusExplicitSign,
      Fintype.sum_prod_type, Fin.sum_univ_succ, pow_add, pow_mul]

/-- **Fourier inversion of the matching sign.** The sign of every matching is the combination of
the four seam characters of its parity class with the Fourier coefficients of the explicit sign. -/
theorem squareTorusPermutationSign_eq_sum_character (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    ((squareTorusPermutationSign n M : ℤ) : ℚ) =
      ∑ τ : TorusParityClass, torusParityFourierCoeff (squareTorusExplicitSign n) τ *
        (torusParityCharacter τ (squareTorusSeamParity n M) : ℚ) := by
  rw [squareTorusPermutationSign_eq_explicitSign,
    torusParityFourier_inversion (squareTorusExplicitSign n) (squareTorusSeamParity n M)]

/-- The sign of a matching squares to one. -/
theorem squareTorusPermutationSign_mul_self (n : ℕ) (M : SquareTorusOrientationMatching n) :
    squareTorusPermutationSign n M * squareTorusPermutationSign n M = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (squareTorusOrientationMatchingPerm M)) with h | h
  all_goals simp [squareTorusPermutationSign, h]


end TiltedIsing.Impl.Dimers

end
