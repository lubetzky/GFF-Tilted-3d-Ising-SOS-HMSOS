-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2SeamGreenLimit
public import TiltedIsing.Impl.Dimers.Input2FourSeam
public import TiltedIsing.Impl.Dimers.TorusPressureTaggedDeterminant

import Mathlib.Tactic

/-!
# The inverse of the seam-twisted Kasteleyn matrix as a tagged Green sum

This module is the first half of stage D of the proof of the weighted bulk local statistics input.
For offsets `τ₁, τ₂ ∈ [0, 1]` such that the Kasteleyn symbol does not vanish on the tagged grid of
side `n + 3`, the inverse of `K = squareTorusTwistedKasteleynMatrix n w α β`, with the seam
monodromies `α = pressureTaggedTwist n τ₁` and `β = pressureTaggedTwist n τ₂`, is the matrix
`squareTorusTaggedGreenMatrix n w τ₁ τ₂` with entries
`(r, q) ↦ taggedGreenSum w (n + 3) τ₁ τ₂ (r.1.val - q.1.val, r.2.val - q.2.val)`,
for the raw representatives `ZMod.val` and with no sign
(`squareTorusTwistedKasteleynMatrix_inv_eq_taggedGreen`). The proof checks `K * G = 1` directly:
the Fourier modes `z_i ^ (q.1.val) * u_j ^ (q.2.val)` with `z_i^(n+3) = α`, `u_j^(n+3) = β` are
eigenvectors of `K` (this is the content of the seam factor), and are orthogonal over the grid.
This is the explicit inverse of Kasteleyn, The statistics of dimers on a lattice, 1961, in the
form of Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3, and
Cohn–Kenyon–Propp, A variational principle for domino tilings, 2001 (arXiv:math/0008220).

The second statement (`taggedGreenSum_add_mul`) is the quasi-periodicity of the tagged sum: shifting
the argument by the side `n + 3` multiplies it by the seam monodromy.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The `i`th phase `exp (I ξ_i)` of the centered tagged grid of side `m` with offset `τ`, so that
`pressureTaggedGrid m τ₁ τ₂ i j = (ξ_i, ξ_j)` has phases `taggedPhase m τ₁ i`, `taggedPhase m τ₂ j`. -/
noncomputable def taggedPhase (m : ℕ) (τ : ℝ) (i : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((-Real.pi + 2 * Real.pi * (((i : ℝ) + τ) / m) : ℝ) : ℂ))

theorem taggedPhase_ne_zero (m : ℕ) (τ : ℝ) (i : ℕ) : taggedPhase m τ i ≠ 0 :=
  Complex.exp_ne_zero _

theorem taggedPhase_eq (n : ℕ) (τ : ℝ) (i : ℕ) :
    taggedPhase (n + 3) τ i =
      pressureTaggedRoot n τ * Complex.exp (2 * Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ)) ^ i := by
  have hm : ((n + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by omega)
  rw [taggedPhase, pressureTaggedRoot, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The `(n+3)`rd power of every tagged phase is the seam monodromy. -/
theorem taggedPhase_pow (n : ℕ) (τ : ℝ) (i : ℕ) :
    taggedPhase (n + 3) τ i ^ (n + 3) = pressureTaggedTwist n τ := by
  have hprim := Complex.isPrimitiveRoot_exp (n + 3) (by omega)
  rw [taggedPhase_eq, mul_pow, pressureTaggedTwist, ← pow_mul, mul_comm i, pow_mul,
    hprim.pow_eq_one, one_pow, mul_one]

/-- Orthogonality of the tagged phases over the grid. -/
theorem sum_taggedPhase_zpow (n : ℕ) (τ : ℝ) (d : ℤ) (hd : |d| < ((n + 3 : ℕ) : ℤ)) :
    ∑ i ∈ Finset.range (n + 3), taggedPhase (n + 3) τ i ^ d =
      if d = 0 then ((n + 3 : ℕ) : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ)) with hω
  have hprim : IsPrimitiveRoot ω (n + 3) := Complex.isPrimitiveRoot_exp (n + 3) (by omega)
  have hterm : ∀ i : ℕ, taggedPhase (n + 3) τ i ^ d =
      pressureTaggedRoot n τ ^ d * (ω ^ d) ^ i := by
    intro i
    rw [taggedPhase_eq, mul_zpow]
    congr 1
    rw [← zpow_natCast ω i, ← zpow_natCast (ω ^ d) i, ← zpow_mul, ← zpow_mul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · simp only [hd0, ↓reduceIte]
    have hne : ω ^ d ≠ 1 := by
      intro h
      exact hd0 (Int.eq_zero_of_abs_lt_dvd ((hprim.zpow_eq_one_iff_dvd d).mp h) hd)
    rw [geom_sum_eq hne]
    have h1 : (ω ^ d) ^ (n + 3) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow]
    rw [h1]
    simp

/-- The Green integrand at a tagged grid point, when the symbol does not vanish there. -/
theorem freeGreenKernelIntegrand_tagged (w : LiquidHoneycombWeights) (n : ℕ) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) (i j : ℕ)
    (hi : i < n + 3) (hj : j < n + 3)
    (hμ : kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) (x : ℤ × ℤ) :
    freeGreenKernelIntegrand w x (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) =
      (kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
        (taggedPhase (n + 3) τ₁ i ^ x.1 * taggedPhase (n + 3) τ₂ j ^ x.2) := by
  unfold freeGreenKernelIntegrand
  have hmem := pressureTaggedGrid_mem_square (n + 3) (by omega) τ₁ τ₂ hτ₁ hτ₂ i j hi hj
  simp only [hmem, ne_eq, hμ, not_false_eq_true, ↓reduceDIte]
  unfold kasteleynReciprocal
  congr 1
  have he : Complex.I * (((pressureTaggedGrid (n + 3) τ₁ τ₂ i j).1 * x.1 +
        (pressureTaggedGrid (n + 3) τ₁ τ₂ i j).2 * x.2 : ℝ) : ℂ) =
      (x.1 : ℂ) * (Complex.I * ((pressureTaggedGrid (n + 3) τ₁ τ₂ i j).1 : ℂ)) +
        (x.2 : ℂ) * (Complex.I * ((pressureTaggedGrid (n + 3) τ₁ τ₂ i j).2 : ℂ)) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul]
  rfl

/-- The tagged Green sum, written with the phases of the grid. -/
theorem taggedGreenSum_eq_sum (w : LiquidHoneycombWeights) (n : ℕ) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) (x : ℤ × ℤ) :
    taggedGreenSum w (n + 3) τ₁ τ₂ x =
      (((n + 3 : ℕ) : ℂ) ^ 2)⁻¹ * ∑ i ∈ Finset.range (n + 3), ∑ j ∈ Finset.range (n + 3),
        (kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
          (taggedPhase (n + 3) τ₁ i ^ x.1 * taggedPhase (n + 3) τ₂ j ^ x.2) := by
  unfold taggedGreenSum
  rw [Complex.real_smul]
  congr 1
  · push_cast
    rfl
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact freeGreenKernelIntegrand_tagged w n τ₁ τ₂ hτ₁ hτ₂ i j (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) (hnz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)) x

/-- **Quasi-periodicity of the tagged Green sum**: shifting the argument by the side of the torus
multiplies the sum by the seam monodromy in the corresponding coordinate. -/
theorem taggedGreenSum_add_mul (w : LiquidHoneycombWeights) (n : ℕ) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) (x e : ℤ × ℤ) :
    taggedGreenSum w (n + 3) τ₁ τ₂ (x.1 + (n + 3 : ℕ) * e.1, x.2 + (n + 3 : ℕ) * e.2) =
      pressureTaggedTwist n τ₁ ^ e.1 * pressureTaggedTwist n τ₂ ^ e.2 *
        taggedGreenSum w (n + 3) τ₁ τ₂ x := by
  have hz : ∀ i : ℕ, taggedPhase (n + 3) τ₁ i ^ (x.1 + ((n + 3 : ℕ) : ℤ) * e.1) =
      taggedPhase (n + 3) τ₁ i ^ x.1 * pressureTaggedTwist n τ₁ ^ e.1 := by
    intro i
    rw [zpow_add₀ (taggedPhase_ne_zero _ _ _), zpow_mul, zpow_natCast, taggedPhase_pow]
  have hu : ∀ j : ℕ, taggedPhase (n + 3) τ₂ j ^ (x.2 + ((n + 3 : ℕ) : ℤ) * e.2) =
      taggedPhase (n + 3) τ₂ j ^ x.2 * pressureTaggedTwist n τ₂ ^ e.2 := by
    intro j
    rw [zpow_add₀ (taggedPhase_ne_zero _ _ _), zpow_mul, zpow_natCast, taggedPhase_pow]
  rw [taggedGreenSum_eq_sum w n τ₁ τ₂ hτ₁ hτ₂ hnz, taggedGreenSum_eq_sum w n τ₁ τ₂ hτ₁ hτ₂ hnz]
  simp only [hz, hu]
  have hc : ∀ i j : ℕ, (kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
      (taggedPhase (n + 3) τ₁ i ^ x.1 * pressureTaggedTwist n τ₁ ^ e.1 *
        (taggedPhase (n + 3) τ₂ j ^ x.2 * pressureTaggedTwist n τ₂ ^ e.2)) =
      pressureTaggedTwist n τ₁ ^ e.1 * pressureTaggedTwist n τ₂ ^ e.2 *
        ((kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
          (taggedPhase (n + 3) τ₁ i ^ x.1 * taggedPhase (n + 3) τ₂ j ^ x.2)) := by
    intro i j
    ring
  simp only [hc, ← Finset.mul_sum]
  ring

/-- The candidate inverse of the seam-twisted Kasteleyn matrix: the tagged Green sum at the
difference of the raw representatives of the two torus coordinates. -/
noncomputable def squareTorusTaggedGreenMatrix (n : ℕ) (w : LiquidHoneycombWeights) (τ₁ τ₂ : ℝ) :
    Matrix (ZMod (n + 3) × ZMod (n + 3)) (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun r q =>
  taggedGreenSum w (n + 3) τ₁ τ₂ (((r.1.val : ℤ) - q.1.val), ((r.2.val : ℤ) - q.2.val))

/-- The seam factor of a coordinate shifts the exponent of a phase of monodromy `α`. -/
theorem seamFactor_mul_zpow_shift (n : ℕ) (z α : ℂ) (hz0 : z ≠ 0) (hz : z ^ (n + 3) = α)
    (q : ZMod (n + 3)) (p : ℤ) :
    (if q.val + 1 = n + 3 then α else 1) * z ^ (((q + 1).val : ℤ) - p) =
      z * z ^ ((q.val : ℤ) - p) := by
  have : NeZero (n + 3) := ⟨by omega⟩
  have : Fact (1 < n + 3) := ⟨by omega⟩
  have hnat : (if q.val + 1 = n + 3 then α else 1) * z ^ (q + 1).val = z * z ^ q.val := by
    rw [ZMod.val_add, ZMod.val_one]
    by_cases h : q.val + 1 = n + 3
    · simp only [h, ite_true, Nat.mod_self]
      calc
        α * z ^ 0 = z ^ (n + 3) := by simp [hz]
        _ = z ^ (q.val + 1) := by rw [h]
        _ = z * z ^ q.val := by rw [pow_succ]; ring
    · have hle : q.val + 1 ≤ n + 3 := Nat.succ_le_of_lt q.val_lt
      have hlt : q.val + 1 < n + 3 := Nat.lt_of_le_of_ne hle h
      simp only [h, ite_false]
      rw [Nat.mod_eq_of_lt hlt, pow_succ]
      ring
  rw [zpow_sub₀ hz0, zpow_sub₀ hz0, zpow_natCast, zpow_natCast]
  calc (if q.val + 1 = n + 3 then α else 1) * (z ^ (q + 1).val / z ^ p) =
        ((if q.val + 1 = n + 3 then α else 1) * z ^ (q + 1).val) / z ^ p := by ring
    _ = (z * z ^ q.val) / z ^ p := by rw [hnat]
    _ = _ := by ring

/-- **Explicit inverse, as a right inverse.** If the Kasteleyn symbol does not vanish on the tagged
grid, then `K_{α,β} * G = 1` for `G` the tagged Green matrix. -/
theorem squareTorusTwistedKasteleynMatrix_mul_taggedGreen (n : ℕ) (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) :
    squareTorusTwistedKasteleynMatrix n w (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂) *
        squareTorusTaggedGreenMatrix n w τ₁ τ₂ = 1 := by
  classical
  have : NeZero (n + 3) := ⟨by omega⟩
  ext q p
  rw [Matrix.mul_apply]
  simp_rw [squareTorusTwistedKasteleynMatrix, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  -- the three entries of the inverse, written as sums over the grid
  set a : ℂ := (w.a : ℂ) with ha
  set b : ℂ := (w.b : ℂ) with hb
  set c : ℂ := (w.c : ℂ) with hc
  set α := pressureTaggedTwist n τ₁ with hα
  set β := pressureTaggedTwist n τ₂ with hβ
  set x₀ : ℤ × ℤ := ((q.1.val : ℤ) - p.1.val, (q.2.val : ℤ) - p.2.val) with hx₀
  set x₁ : ℤ × ℤ := (((q.1 + 1).val : ℤ) - p.1.val, (q.2.val : ℤ) - p.2.val) with hx₁
  set x₂ : ℤ × ℤ := ((q.1.val : ℤ) - p.1.val, ((q.2 + 1).val : ℤ) - p.2.val) with hx₂
  have e₀ : squareTorusTaggedGreenMatrix n w τ₁ τ₂ q p = taggedGreenSum w (n + 3) τ₁ τ₂ x₀ := rfl
  have e₁ : squareTorusTaggedGreenMatrix n w τ₁ τ₂ (q + (1, 0)) p =
      taggedGreenSum w (n + 3) τ₁ τ₂ x₁ := by
    simp only [squareTorusTaggedGreenMatrix, Prod.fst_add, Prod.snd_add, add_zero, hx₁]
  have e₂ : squareTorusTaggedGreenMatrix n w τ₁ τ₂ (q + (0, 1)) p =
      taggedGreenSum w (n + 3) τ₁ τ₂ x₂ := by
    simp only [squareTorusTaggedGreenMatrix, Prod.fst_add, Prod.snd_add, add_zero, hx₂]
  rw [e₀, e₁, e₂, taggedGreenSum_eq_sum w n τ₁ τ₂ hτ₁ hτ₂ hnz,
    taggedGreenSum_eq_sum w n τ₁ τ₂ hτ₁ hτ₂ hnz, taggedGreenSum_eq_sum w n τ₁ τ₂ hτ₁ hτ₂ hnz]
  -- pointwise identity on the grid
  have key : ∀ i ∈ Finset.range (n + 3), ∀ j ∈ Finset.range (n + 3),
      a * ((kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
          (taggedPhase (n + 3) τ₁ i ^ x₀.1 * taggedPhase (n + 3) τ₂ j ^ x₀.2)) +
        b * (if q.1.val + 1 = n + 3 then α else 1) *
          ((kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
            (taggedPhase (n + 3) τ₁ i ^ x₁.1 * taggedPhase (n + 3) τ₂ j ^ x₁.2)) +
        c * (if q.2.val + 1 = n + 3 then β else 1) *
          ((kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j))⁻¹ *
            (taggedPhase (n + 3) τ₁ i ^ x₂.1 * taggedPhase (n + 3) τ₂ j ^ x₂.2)) =
        taggedPhase (n + 3) τ₁ i ^ x₀.1 * taggedPhase (n + 3) τ₂ j ^ x₀.2 := by
    intro i hi j hj
    have hμ := hnz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    set z := taggedPhase (n + 3) τ₁ i with hz
    set u := taggedPhase (n + 3) τ₂ j with hu
    set μ := kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) with hμdef
    have hμ' : μ = a + b * z + c * u := rfl
    have s₁ := seamFactor_mul_zpow_shift n z α (taggedPhase_ne_zero _ _ _)
      (taggedPhase_pow n τ₁ i) q.1 (p.1.val : ℤ)
    have s₂ := seamFactor_mul_zpow_shift n u β (taggedPhase_ne_zero _ _ _)
      (taggedPhase_pow n τ₂ j) q.2 (p.2.val : ℤ)
    have hinv : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ
    have t₁ : b * (if q.1.val + 1 = n + 3 then α else 1) *
          (μ⁻¹ * (z ^ x₁.1 * u ^ x₁.2)) = b * μ⁻¹ * (z * (z ^ x₀.1 * u ^ x₀.2)) := by
      calc _ = b * μ⁻¹ * (((if q.1.val + 1 = n + 3 then α else 1) * z ^ x₁.1) * u ^ x₁.2) := by
            ring
        _ = b * μ⁻¹ * ((z * z ^ x₀.1) * u ^ x₀.2) := by
            rw [show x₁.1 = ((q.1 + 1).val : ℤ) - p.1.val from rfl, s₁]
        _ = _ := by ring
    have t₂ : c * (if q.2.val + 1 = n + 3 then β else 1) *
          (μ⁻¹ * (z ^ x₂.1 * u ^ x₂.2)) = c * μ⁻¹ * (u * (z ^ x₀.1 * u ^ x₀.2)) := by
      calc _ = c * μ⁻¹ * (z ^ x₂.1 * ((if q.2.val + 1 = n + 3 then β else 1) * u ^ x₂.2)) := by
            ring
        _ = c * μ⁻¹ * (z ^ x₀.1 * (u * u ^ x₀.2)) := by
            rw [show x₂.2 = ((q.2 + 1).val : ℤ) - p.2.val from rfl, s₂]
        _ = _ := by ring
    rw [t₁, t₂]
    calc _ = (μ⁻¹ * (a + b * z + c * u)) * (z ^ x₀.1 * u ^ x₀.2) := by ring
      _ = _ := by rw [← hμ', hinv, one_mul]
  have hS : ∀ (κ : ℂ) (F : ℕ → ℕ → ℂ), κ * ((((n + 3 : ℕ) : ℂ) ^ 2)⁻¹ *
      ∑ i ∈ Finset.range (n + 3), ∑ j ∈ Finset.range (n + 3), F i j) =
      (((n + 3 : ℕ) : ℂ) ^ 2)⁻¹ *
        ∑ i ∈ Finset.range (n + 3), ∑ j ∈ Finset.range (n + 3), κ * F i j := by
    intro κ F
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
  rw [hS, hS, hS, ← mul_add, ← mul_add]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => key i hi j hj)),
    ← Finset.sum_mul_sum]
  have hlt : ∀ r : ZMod (n + 3), ((r.val : ℤ)) < ((n + 3 : ℕ) : ℤ) := fun r => by
    exact_mod_cast ZMod.val_lt r
  have h1 : |x₀.1| < ((n + 3 : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [hlt q.1, hlt p.1, (Int.natCast_nonneg q.1.val),
      (Int.natCast_nonneg p.1.val)]
  have h2 : |x₀.2| < ((n + 3 : ℕ) : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [hlt q.2, hlt p.2, (Int.natCast_nonneg q.2.val),
      (Int.natCast_nonneg p.2.val)]
  rw [sum_taggedPhase_zpow n τ₁ x₀.1 h1, sum_taggedPhase_zpow n τ₂ x₀.2 h2, Matrix.one_apply]
  have hq1 : x₀.1 = 0 ↔ q.1 = p.1 := by
    rw [show x₀.1 = (q.1.val : ℤ) - p.1.val from rfl, sub_eq_zero, Nat.cast_inj]
    exact (ZMod.val_injective _).eq_iff
  have hq2 : x₀.2 = 0 ↔ q.2 = p.2 := by
    rw [show x₀.2 = (q.2.val : ℤ) - p.2.val from rfl, sub_eq_zero, Nat.cast_inj]
    exact (ZMod.val_injective _).eq_iff
  have hm : ((n + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by omega)
  by_cases e1 : q.1 = p.1 <;> by_cases e2 : q.2 = p.2
  · have : q = p := Prod.ext e1 e2
    simp only [hq1.mpr e1, hq2.mpr e2, this, ↓reduceIte]
    field_simp
  · have : q ≠ p := fun h => e2 (by rw [h])
    simp [hq1, hq2, e1, e2, this]
  · have : q ≠ p := fun h => e1 (by rw [h])
    simp [hq1, hq2, e1, e2, this]
  · have : q ≠ p := fun h => e1 (by rw [h])
    simp [hq1, hq2, e1, e2, this]

/-- **The explicit inverse of the seam-twisted Kasteleyn matrix** (stage D1). If the Kasteleyn
symbol does not vanish on the tagged grid of side `n + 3` with offsets `τ₁, τ₂ ∈ [0, 1]`, then
the inverse of `K_{α,β}` with `α = pressureTaggedTwist n τ₁`, `β = pressureTaggedTwist n τ₂` is
the matrix `r, q ↦ taggedGreenSum w (n + 3) τ₁ τ₂ (r.1.val - q.1.val, r.2.val - q.2.val)`. -/
theorem squareTorusTwistedKasteleynMatrix_inv_eq_taggedGreen (n : ℕ) (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0) :
    (squareTorusTwistedKasteleynMatrix n w (pressureTaggedTwist n τ₁)
        (pressureTaggedTwist n τ₂))⁻¹ = squareTorusTaggedGreenMatrix n w τ₁ τ₂ :=
  Matrix.inv_eq_right_inv
    (squareTorusTwistedKasteleynMatrix_mul_taggedGreen n w τ₁ τ₂ hτ₁ hτ₂ hnz)

/-- The tagged symbols are nonzero when the twisted Kasteleyn matrix is invertible. -/
theorem kasteleynSymbol_tagged_ne_zero_of_isUnit_det (n : ℕ) (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℝ) (hdet : IsUnit (Matrix.det (squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂)))) :
    ∀ i < n + 3, ∀ j < n + 3,
      kasteleynSymbol w (pressureTaggedGrid (n + 3) τ₁ τ₂ i j) ≠ 0 := by
  rw [squareTorusTwistedDet_eq_taggedProduct, isUnit_iff_ne_zero] at hdet
  intro i hi j hj
  have h1 := (Finset.prod_ne_zero_iff.mp hdet) ⟨i, hi⟩ (Finset.mem_univ _)
  exact (Finset.prod_ne_zero_iff.mp h1) ⟨j, hj⟩ (Finset.mem_univ _)

end TiltedIsing.Impl.Dimers

end
