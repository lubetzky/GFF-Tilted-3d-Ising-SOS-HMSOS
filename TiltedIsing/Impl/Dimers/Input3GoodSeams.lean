-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2PatternLimit

import Mathlib.Tactic

/-!
# Three good seams for every side

This module is step (1), second half, of the proof of the free liquid law existence input. The two liquid zeros are `(α, -β)` and `(-α, β)`. For the
side `N = n + 3` choose, independently for the first and the second momentum coordinate, the tag
offset in `{0, 1/2}` that keeps both zeros at least a quarter mesh away in that coordinate
(`pressureSeparatedOffset`, `TorusPressureGoodGrid`). A seam is a pair of tags; it is `good`
(`SquareTorusSeamGood`) when its tagged grid is `(π/2)/N`-separated from both zeros, which holds
as soon as one of its two tags is the good tag of its coordinate. Hence at most one seam fails to
contain a good tag; `squareTorusBadSeam` is some seam (fixed by choice) whose other three seams
are good. These three are good for every `n`, with the same separation constant, so no
Diophantine condition on the weights and no choice of subsequence is needed. The idea is that of
the quarter-mesh offsets of `TorusPressureGoodGrid` (used there for the logarithmic pressure); it
replaces the choice of a subsequence in Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006
(arXiv:math-ph/0311005), §4.3.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open RG

/-- Quarter-mesh separation in the second coordinate gives the Euclidean separation `(π/2)/m`. -/
theorem pressureTaggedGrid_distance_lower_of_secondCoordinate
    (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ) (z : ℝ × ℝ)
    (hcoord : ∀ k : ℤ, (1 / 4 : ℝ) ≤
      |((z.2 + Real.pi) * (m : ℝ) / (2 * Real.pi)) - ((k : ℝ) + τ₂)|)
    (i j : ℕ) :
    (Real.pi / 2) / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hj : (1 / 4 : ℝ) ≤
      |((j : ℝ) + τ₂) - ((z.2 + Real.pi) * (m : ℝ) / (2 * Real.pi))| := by
    simpa only [Int.cast_natCast, abs_sub_comm] using hcoord (j : ℤ)
  have he : (pressureTaggedGrid m τ₁ τ₂ i j - z).2 =
      (2 * Real.pi / (m : ℝ)) *
        (((j : ℝ) + τ₂) - ((z.2 + Real.pi) * (m : ℝ) / (2 * Real.pi))) := by
    dsimp [pressureTaggedGrid]
    field_simp
    ring
  have hnorm : |(pressureTaggedGrid m τ₁ τ₂ i j - z).2| ≤
      momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) :=
    (norm_snd_le _).trans (momentumProductNorm_le _)
  apply le_trans _ hnorm
  rw [he, abs_mul, abs_of_pos hs]
  have hscale := mul_le_mul_of_nonneg_left hj hs.le
  have hc : (Real.pi / 2) / (m : ℝ) = (2 * Real.pi / (m : ℝ)) * (1 / 4) := by ring
  rwa [← hc] at hscale

/-- The good first-coordinate tag for the side `n + 3`: it keeps both zeros a quarter mesh away
in the first coordinate. -/
theorem pressureGoodOffset_separated_any (w : LiquidHoneycombWeights) (n : ℕ) (τ₂ : ℝ)
    (i j : ℕ) :
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (pressureGoodOffset w n) τ₂ i j -
        liquidRootPlus w) ∧
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (pressureGoodOffset w n) τ₂ i j -
        liquidRootMinus w) := by
  let u := ((liquidRootPlus w).1 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi)
  constructor
  · apply pressureTaggedGrid_distance_lower_of_coordinate (n + 3) (by omega)
    exact pressureSeparatedOffset_distance u
  · apply pressureTaggedGrid_distance_lower_of_coordinate (n + 3) (by omega)
    intro k
    have h := pressureSeparatedOffset_reflected_distance u (n + 3 : ℤ) k
    have he : ((n + 3 : ℤ) : ℝ) - u =
        ((liquidRootMinus w).1 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi) := by
      dsimp [u, liquidRootPlus, liquidRootMinus]
      push_cast
      field_simp
      ring
    rw [he] at h
    exact h

/-- The good second-coordinate tag for the side `n + 3`: it keeps both zeros a quarter mesh away
in the second coordinate. -/
noncomputable def pressureGoodOffsetSecond (w : LiquidHoneycombWeights) (n : ℕ) : ℝ :=
  pressureSeparatedOffset (((liquidRootPlus w).2 + Real.pi) *
    ((n + 3 : ℕ) : ℝ) / (2 * Real.pi))

theorem pressureGoodOffsetSecond_cases (w : LiquidHoneycombWeights) (n : ℕ) :
    pressureGoodOffsetSecond w n = 0 ∨ pressureGoodOffsetSecond w n = 1 / 2 :=
  pressureSeparatedOffset_cases _

/-- Both zeros stay a `(π/2)/N` away from every tagged grid whose second tag is the good one,
for every first tag. -/
theorem pressureGoodOffsetSecond_separated (w : LiquidHoneycombWeights) (n : ℕ) (τ₁ : ℝ)
    (i j : ℕ) :
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) τ₁ (pressureGoodOffsetSecond w n) i j -
        liquidRootPlus w) ∧
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) τ₁ (pressureGoodOffsetSecond w n) i j -
        liquidRootMinus w) := by
  let u := ((liquidRootPlus w).2 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi)
  constructor
  · apply pressureTaggedGrid_distance_lower_of_secondCoordinate (n + 3) (by omega)
    exact pressureSeparatedOffset_distance u
  · apply pressureTaggedGrid_distance_lower_of_secondCoordinate (n + 3) (by omega)
    intro k
    have h := pressureSeparatedOffset_reflected_distance u (n + 3 : ℤ) k
    have he : ((n + 3 : ℤ) : ℝ) - u =
        ((liquidRootMinus w).2 + Real.pi) * ((n + 3 : ℕ) : ℝ) / (2 * Real.pi) := by
      dsimp [u, liquidRootPlus, liquidRootMinus]
      push_cast
      field_simp
      ring
    rw [he] at h
    exact h

/-- The tag offset realizing a seam sign is injective in the seam. -/
theorem seamTagOffset_injective (n : ℕ) : Function.Injective (seamTagOffset n) := by
  intro s t hst
  have h := congrArg (pressureTaggedTwist n) hst
  rw [pressureTaggedTwist_seamTagOffset, pressureTaggedTwist_seamTagOffset] at h
  cases s <;> cases t <;> first | rfl | (exfalso; simp [squareTorusSeamSign] at h; try norm_num at h)

/-- Every tag offset in `{0, 1/2}` is the tag of a unique seam sign. -/
theorem exists_seamTagOffset_eq (n : ℕ) (g : ℝ) (hg : g = 0 ∨ g = 1 / 2) :
    ∃ t : Bool, seamTagOffset n t = g := by
  by_contra hcon
  push Not at hcon
  have hT := seamTagOffset_cases n true
  have hF := seamTagOffset_cases n false
  have hne := (seamTagOffset_injective n).ne (Bool.false_ne_true)
  have h1 := hcon true
  have h2 := hcon false
  rcases hg with rfl | rfl <;> rcases hT with hT | hT <;> rcases hF with hF | hF <;>
    simp_all

/-- **The seam `τ` is good for the side `n + 3`.** Its tagged grid, with the tag offsets
realizing the seam signs, stays at distance at least `(π/2)/(n + 3)` from both liquid zeros, at
every grid point. -/
def SquareTorusSeamGood (w : LiquidHoneycombWeights) (n : ℕ) (τ : Bool × Bool) : Prop :=
  ∀ i j : ℕ,
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (seamTagOffset n τ.1) (seamTagOffset n τ.2) i j -
        liquidRootPlus w) ∧
    (Real.pi / 2) / ((n + 3 : ℕ) : ℝ) ≤
      momentumNorm (pressureTaggedGrid (n + 3) (seamTagOffset n τ.1) (seamTagOffset n τ.2) i j -
        liquidRootMinus w)

/-- A seam whose first tag is the good first tag is good. -/
theorem squareTorusSeamGood_of_first (w : LiquidHoneycombWeights) (n : ℕ) (τ : Bool × Bool)
    (h : seamTagOffset n τ.1 = pressureGoodOffset w n) : SquareTorusSeamGood w n τ := by
  intro i j
  rw [h]
  exact pressureGoodOffset_separated_any w n _ i j

/-- A seam whose second tag is the good second tag is good. -/
theorem squareTorusSeamGood_of_second (w : LiquidHoneycombWeights) (n : ℕ) (τ : Bool × Bool)
    (h : seamTagOffset n τ.2 = pressureGoodOffsetSecond w n) : SquareTorusSeamGood w n τ := by
  intro i j
  rw [h]
  exact pressureGoodOffsetSecond_separated w n _ i j

/-- **Three good seams for every side.** For every liquid weight and every `n` there is a seam,
the bad seam, such that the other three are good, with the uniform separation constant `π/2`. -/
theorem exists_badSeam (w : LiquidHoneycombWeights) (n : ℕ) :
    ∃ β : Bool × Bool, ∀ τ : Bool × Bool, τ ≠ β → SquareTorusSeamGood w n τ := by
  obtain ⟨t₁, ht₁⟩ := exists_seamTagOffset_eq n (pressureGoodOffset w n)
    (pressureSeparatedOffset_cases _)
  obtain ⟨t₂, ht₂⟩ := exists_seamTagOffset_eq n (pressureGoodOffsetSecond w n)
    (pressureGoodOffsetSecond_cases w n)
  refine ⟨(!t₁, !t₂), fun τ hτ => ?_⟩
  by_cases h1 : τ.1 = t₁
  · exact squareTorusSeamGood_of_first w n τ (by rw [h1, ht₁])
  · by_cases h2 : τ.2 = t₂
    · exact squareTorusSeamGood_of_second w n τ (by rw [h2, ht₂])
    · exfalso
      apply hτ
      have e1 : τ.1 = !t₁ := by cases h : τ.1 <;> cases t₁ <;> simp_all
      have e2 : τ.2 = !t₂ := by cases h : τ.2 <;> cases t₂ <;> simp_all
      exact Prod.ext e1 e2

/-- The bad seam of the side `n + 3`, fixed by choice. -/
noncomputable def squareTorusBadSeam (w : LiquidHoneycombWeights) (n : ℕ) : Bool × Bool :=
  Classical.choose (exists_badSeam w n)

/-- Every seam other than `squareTorusBadSeam` is good. -/
theorem squareTorusSeamGood_of_ne_badSeam (w : LiquidHoneycombWeights) (n : ℕ)
    {τ : Bool × Bool} (hτ : τ ≠ squareTorusBadSeam w n) : SquareTorusSeamGood w n τ :=
  Classical.choose_spec (exists_badSeam w n) τ hτ

/-- **Invertibility on a good seam.** The Kasteleyn matrix of a good seam is invertible. -/
theorem isUnit_det_seamKasteleynMatrix_of_good (w : LiquidHoneycombWeights) (n : ℕ)
    (τ : Bool × Bool) (hτ : SquareTorusSeamGood w n τ) :
    IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)) := by
  have hrw : squareTorusSeamKasteleynMatrix n w τ = squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n (seamTagOffset n τ.1))
      (pressureTaggedTwist n (seamTagOffset n τ.2)) :=
    squareTorusSeamKasteleynMatrix_eq_twisted n w τ
  rw [hrw, squareTorusTwistedDet_eq_taggedProduct, isUnit_iff_ne_zero]
  obtain ⟨A, B, -, -, henv⟩ := kasteleynReciprocal_le_two_root_envelope w
  have hmpos : 0 < ((n + 3 : ℕ) : ℝ) := by positivity
  have hc : 0 < Real.pi / 2 := by positivity
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  obtain ⟨hp, hm⟩ := hτ i.val j.val
  exact (henv _ (pressureTaggedGrid_mem_square (n + 3) (by omega) _ _
      (seamTagOffset_mem n τ.1) (seamTagOffset_mem n τ.2) i.val j.val i.is_lt j.is_lt)
    ((div_pos hc hmpos).trans_le hp) ((div_pos hc hmpos).trans_le hm)).1


end TiltedIsing.Impl.Dimers

end
