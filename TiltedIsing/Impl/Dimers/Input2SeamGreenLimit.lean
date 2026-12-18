-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureGoodGrid

import Mathlib.Tactic

/-!
# Seam-twisted Green sums along a separated subsequence

This module starts stage E of the proof of the weighted bulk local statistics input. The sum
`taggedGreenSum w m τ₁ τ₂ x` is the normalized Riemann sum of the free Green integrand over the
`m × m` tagged momentum grid with offsets `τ₁`, `τ₂`. For the offsets in `{0, 1/2}` these are the
four seam-twisted grids of the torus of side `m` (periodic or antiperiodic according to the parity
of `m`, as in `pressureTaggedTwist_realizes_seam`).

The target of stage E is `TaggedGreenSubsequenceLimit`: along every subsequence of sides on which
the four grids stay at distance of order `1/m` from the two zeros of the symbol, all four sums
converge to the free Green kernel at every lattice point. Following Kenyon–Okounkov–Sheffield,
Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3, such a subsequence exists
(`exists_strictMono_pressureTaggedGrid_separated`, proved here); the conditional statement is proved
in `Input2GreenLimit` (`taggedGreenSubsequenceLimit_holds`).
-/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- The normalized Riemann sum of the free Green integrand over the `m × m` tagged momentum grid
with offsets `τ₁`, `τ₂`. -/
@[expose] noncomputable def taggedGreenSum (w : LiquidHoneycombWeights) (m : ℕ) (τ₁ τ₂ : ℝ)
    (x : ℤ × ℤ) : ℂ :=
  (((m : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
    freeGreenKernelIntegrand w x (pressureTaggedGrid m τ₁ τ₂ i j)

/-- The statement of stage E, in conditional form. Let `φ` be strictly increasing and `c > 0`
such that, for every side `φ j + 3`, every first offset `τ₁ ∈ {0, 1/2}` and every second offset
`τ₂`, the tagged grid stays at distance at least `c / (φ j + 3)` from both liquid zeros (the
conclusion of `exists_strictMono_pressureTaggedGrid_separated`). Then, at every lattice point `x`,
the sums over the four seam-twisted grids (all offsets in `{0, 1/2}²`) converge to the free Green
kernel along `φ`. The condition on `φ` is necessary: for rational `α / π` the symbol vanishes on
the grid for infinitely many sides. -/
@[expose] def TaggedGreenSubsequenceLimit (w : LiquidHoneycombWeights) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ c : ℝ, 0 < c →
    (∀ j : ℕ, ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → ∀ i i' : ℕ,
      c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootPlus w) ∧
        c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootMinus w)) →
    ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → (τ₂ = 0 ∨ τ₂ = 1 / 2) → ∀ x : ℤ × ℤ,
      Tendsto (fun j => taggedGreenSum w (φ j + 3) τ₁ τ₂ x) atTop (𝓝 (freeGreenKernel w x))

/-- Among two consecutive multiples of an irrational-type number `a ∈ (0,1)`, one stays at
distance at least `min a (1 - a) / 2` from every integer. -/
theorem exists_good_of_consecutive (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (m : ℕ) :
    (∀ k : ℤ, min a (1 - a) / 2 ≤ |(m : ℝ) * a - k|) ∨
      (∀ k : ℤ, min a (1 - a) / 2 ≤ |((m + 1 : ℕ) : ℝ) * a - k|) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hcon
  have hl : min a (1 - a) ≤ |a - ((k' - k : ℤ) : ℝ)| := by
    by_cases hle : k' - k ≤ 0
    · have hcast : ((k' - k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      linarith [min_le_left a (1 - a)]
    · have hge : 1 ≤ k' - k := by omega
      have hcast : (1 : ℝ) ≤ ((k' - k : ℤ) : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonpos (by linarith)]
      linarith [min_le_right a (1 - a)]
  have htri : |a - ((k' - k : ℤ) : ℝ)| ≤
      |((m + 1 : ℕ) : ℝ) * a - k'| + |(m : ℝ) * a - k| := by
    have he : a - ((k' - k : ℤ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) * a - k') - ((m : ℝ) * a - k) := by
      push_cast
      ring
    rw [he]
    exact abs_sub _ _
  linarith

/-- The coordinate separation of a tagged grid with offset in `{0, 1/2}` from the first
coordinate of a root `±α`, when `m α / π` is `δ`-far from every integer, gives the Euclidean
separation `π δ / m`. -/
theorem pressureTaggedGrid_separated_of_good (m : ℕ) (hm : 0 < m) (δ : ℝ) (a : ℝ)
    (hgood : ∀ k : ℤ, δ ≤ |(m : ℝ) * a - k|) (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ = 0 ∨ τ₁ = 1 / 2)
    (z : ℝ × ℝ) (hz : z.1 = Real.pi * a ∨ z.1 = -(Real.pi * a)) (i j : ℕ) :
    Real.pi * δ / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hπ : 0 < Real.pi := Real.pi_pos
  have hcoord : δ / 2 ≤ |((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))| := by
    -- twice the difference is `m a - j'` for an integer `j'`
    have hint : ∃ j' : ℤ, 2 * (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))) =
        (m : ℝ) * a - j' ∨
        2 * (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))) =
          -((m : ℝ) * a - j') := by
      rcases hz with hz | hz <;> rcases hτ₁ with hτ | hτ
      · refine ⟨2 * (i : ℤ) - (m : ℤ), Or.inr ?_⟩
        rw [hz, hτ]
        push_cast
        field_simp
        ring
      · refine ⟨2 * (i : ℤ) + 1 - (m : ℤ), Or.inr ?_⟩
        rw [hz, hτ]
        push_cast
        field_simp
        ring
      · refine ⟨(m : ℤ) - 2 * (i : ℤ), Or.inl ?_⟩
        rw [hz, hτ]
        push_cast
        field_simp
        ring
      · refine ⟨(m : ℤ) - 2 * (i : ℤ) - 1, Or.inl ?_⟩
        rw [hz, hτ]
        push_cast
        field_simp
        ring
    obtain ⟨j', hj' | hj'⟩ := hint
    · have h := hgood j'
      have h2 : |2 * (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi)))| =
          2 * |((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hj'] at h2
      linarith
    · have h := hgood j'
      have h2 : |2 * (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi)))| =
          2 * |((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hj', abs_neg] at h2
      linarith
  have he : (pressureTaggedGrid m τ₁ τ₂ i j - z).1 =
      (2 * Real.pi / (m : ℝ)) *
        (((i : ℝ) + τ₁) - ((z.1 + Real.pi) * (m : ℝ) / (2 * Real.pi))) := by
    dsimp [pressureTaggedGrid]
    field_simp
    ring
  have hnorm : |(pressureTaggedGrid m τ₁ τ₂ i j - z).1| ≤
      momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) :=
    (norm_fst_le _).trans (momentumProductNorm_le _)
  apply le_trans _ hnorm
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (m : ℝ))]
  have hs : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hscale := mul_le_mul_of_nonneg_left hcoord hs.le
  have hc : Real.pi * δ / (m : ℝ) = (2 * Real.pi / (m : ℝ)) * (δ / 2) := by ring
  rwa [hc]

/-- **A subsequence of torus sides separating all four seam grids from both zeros.** There are a
strictly increasing `φ` and `c > 0` such that for every `j`, every first offset `τ₁ ∈ {0, 1/2}`
and every second offset `τ₂`, the tagged grid of side `φ j + 3` has distance at least
`c / (φ j + 3)` from both liquid zeros. This is the choice of subsequence in
Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3: among two
consecutive sides, one has `m α / π` far from the integers, because `α / π ∈ (0, 1)`. -/
theorem exists_strictMono_pressureTaggedGrid_separated (w : LiquidHoneycombWeights) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, ∀ τ₁ τ₂ : ℝ,
      (τ₁ = 0 ∨ τ₁ = 1 / 2) → ∀ i i' : ℕ,
        c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootPlus w) ∧
        c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootMinus w) := by
  set a : ℝ := liquidRootAngle₁ w / Real.pi with ha
  obtain ⟨hα0, hαπ⟩ := (liquidRootAngles_mem_Ioo w).1
  have hπ : 0 < Real.pi := Real.pi_pos
  have ha0 : 0 < a := div_pos hα0 hπ
  have ha1 : a < 1 := (div_lt_one hπ).mpr hαπ
  set δ : ℝ := min a (1 - a) / 2 with hδ
  have hδpos : 0 < δ := by
    have : 0 < min a (1 - a) := lt_min ha0 (by linarith)
    positivity
  have hfreq : ∃ᶠ n : ℕ in atTop, ∀ k : ℤ, δ ≤ |((n + 3 : ℕ) : ℝ) * a - k| := by
    rw [Filter.frequently_atTop]
    intro N
    rcases exists_good_of_consecutive a ha0 ha1 (N + 3) with h | h
    · exact ⟨N, le_refl _, by simpa using h⟩
    · exact ⟨N + 1, Nat.le_succ _, by
        have : N + 1 + 3 = N + 3 + 1 := by omega
        rw [this]
        exact h⟩
  obtain ⟨φ, hφ, hgood⟩ := Filter.extraction_of_frequently_atTop hfreq
  refine ⟨φ, hφ, Real.pi * δ, by positivity, ?_⟩
  intro j τ₁ τ₂ hτ₁ i i'
  have hzplus : (liquidRootPlus w).1 = Real.pi * a ∨ (liquidRootPlus w).1 = -(Real.pi * a) := by
    left
    simp only [liquidRootPlus, ha]
    field_simp
  have hzminus : (liquidRootMinus w).1 = Real.pi * a ∨
      (liquidRootMinus w).1 = -(Real.pi * a) := by
    right
    simp only [liquidRootMinus, ha]
    field_simp
  exact ⟨pressureTaggedGrid_separated_of_good (φ j + 3) (by omega) δ a (hgood j) τ₁ τ₂ hτ₁
      _ hzplus i i',
    pressureTaggedGrid_separated_of_good (φ j + 3) (by omega) δ a (hgood j) τ₁ τ₂ hτ₁
      _ hzminus i i'⟩

end TiltedIsing.Impl.Dimers
