-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubble
import Mathlib.Tactic

/-! # Normalization of the two-source chain

A free paired current carries the negative bubble and a factor L⁻².
One interaction inserts a chirality flip and the factor L² times the
potential multiplier. See §5.7.3 [`sec:height-gaussianity`]. -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Fourier weight of a free two-current cycle, with the minus sign from
the transposition and one inverse area per density. -/
theorem referenceDensityTorusPairWeight_eq_neg_bubble
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    -(∑ k : ReferenceDensityRetainedMode L hL N,
      (((L : ℂ)^2)⁻¹ * referenceDensityRawPropagatorMultiplier L hL N ω (k.val + p)) *
      (((L : ℂ)^2)⁻¹ * referenceDensityRawPropagatorMultiplier L hL N ω k.val)) =
      -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω p) := by
  unfold referenceDensityTorusBubble
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Summing the two retained labels constrained by transfer conservation
leaves the one free loop sum of the bubble. When the translated label
is outside the carrier its cutoff multiplier vanishes. -/
theorem referenceDensityTorusPairedLabels_eq_neg_bubble
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    -(∑ k : ReferenceDensityRetainedMode L hL N,
      ∑ j : ReferenceDensityRetainedMode L hL N,
        if j.val - k.val = p then
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω j) *
          (((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω k)
        else 0) =
      -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω p) := by
  classical
  rw [← referenceDensityTorusPairWeight_eq_neg_bubble]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val + p ∈ referenceDensityRetainedModeSet L N
  · let j : ReferenceDensityRetainedMode L hL N := ⟨k.val + p, hk⟩
    rw [Finset.sum_eq_single j]
    · have hj : j.val - k.val = p := by dsimp [j]; abel
      simp only [hj, if_true]
      rfl
    · intro j' _ hne
      have h : j'.val - k.val ≠ p := by
        intro he
        apply hne
        apply Subtype.ext
        exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
      simp [h]
    · simp
  · have hz : referenceDensityCutoffMultiplier L N (k.val + p) = 0 := by
      simpa only [referenceDensityRetainedModeSet, Set.mem_setOf_eq, not_not] using hk
    have hraw : referenceDensityRawPropagatorMultiplier L hL N ω (k.val + p) = 0 := by
      simp [referenceDensityRawPropagatorMultiplier, hz]
    simp only [hraw, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    have h : j.val - k.val ≠ p := by
      intro h
      have he : j.val = k.val + p := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      exact hk (he ▸ j.property)
    simp [h]

/-- The chirality matrix of one free current pair at a fixed transfer. -/
noncomputable def referenceDensityTorusBubbleCovariance
    (L : ℝ) (hL : 0 < L) (N : ℕ) (p : ℤ × ℤ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun ω => -referenceDensityTorusBubble L hL N ω p

/-- Interaction at a fixed periodic transfer exchanges the two chiralities. -/
noncomputable def referenceDensityTorusChiralityFlip (v : ℂ) : Matrix Bool Bool ℂ :=
  fun a b => if b = !a then v else 0

/-- The weight of an ordered path in chirality space. At fixed transfer the
bubble preserves chirality and the interaction flips it. -/
@[expose] noncomputable def referenceDensityAlternatingChain (B : Bool → ℂ) (v : ℂ) :
    ℕ → Bool → Bool → ℂ
  | 0, a, b => if a = b then B a else 0
  | r + 1, a, b => B a * v * referenceDensityAlternatingChain B v r (!a) b

/-- The normalized ordered path weights are exactly the matrix powers used
in the Neumann resolvent, at each interaction order. -/
theorem referenceDensityAlternatingChain_eq_matrixPower (B : Bool → ℂ)
    (v : ℂ) (r : ℕ) (a b : Bool) :
    referenceDensityAlternatingChain B v r a b =
      ((Matrix.diagonal B * referenceDensityTorusChiralityFlip v)^r * Matrix.diagonal B) a b := by
  induction r generalizing a with
  | zero => simp [referenceDensityAlternatingChain, Matrix.diagonal]
  | succ r ih =>
      let T : Matrix Bool Bool ℂ := Matrix.diagonal B * referenceDensityTorusChiralityFlip v
      change referenceDensityAlternatingChain B v (r+1) a b = (T^(r+1) * Matrix.diagonal B) a b
      rw [referenceDensityAlternatingChain, ih, show T^(r+1) * Matrix.diagonal B =
        T * (T^r * Matrix.diagonal B) by rw [pow_succ', mul_assoc]]
      change B a * v * (T^r * Matrix.diagonal B) (!a) b =
        (T * (T^r * Matrix.diagonal B)) a b
      conv_rhs => rw [Matrix.mul_apply, Fintype.sum_bool]
      have hT (a b : Bool) : T a b = B a * (if b = !a then v else 0) := by
        simp only [T, Matrix.diagonal_mul, referenceDensityTorusChiralityFlip]
      rw [hT, hT]
      cases a <;> simp

/-- Using the finite-cutoff pair weight and the original Fourier interaction
leaves a single inverse area in the whole chain pairing. -/
theorem referenceDensityAlternatingChain_volume
    (L : ℝ) (hL : 0 < L) (B : Bool → ℂ) (v : ℂ) (r : ℕ) (a b : Bool) :
    referenceDensityAlternatingChain (fun ω => ((L : ℂ)^2)⁻¹ * B ω)
      ((L : ℂ)^2 * v) r a b =
      ((L : ℂ)^2)⁻¹ * referenceDensityAlternatingChain B v r a b := by
  have h : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  induction r generalizing a with
  | zero =>
      by_cases hab : a = b <;> simp [referenceDensityAlternatingChain, hab]
  | succ r ih =>
      simp only [referenceDensityAlternatingChain, ih]
      field_simp
      <;> ring

/-- At a fixed periodic transfer, an ordered two-source path with the
actual paired label weights is the corresponding Neumann-series term
with one inverse area for the whole source pairing. -/
theorem referenceDensityTorusOrderedChain_eq_resolventTerm
    (L : ℝ) (hL : 0 < L) (N : ℕ) (p : ℤ × ℤ) (v : ℂ) (r : ℕ) (a b : Bool) :
    let B ω := -referenceDensityTorusBubble L hL N ω p
    let C := referenceDensityTorusBubbleCovariance L hL N p
    referenceDensityAlternatingChain (fun ω => ((L : ℂ)^2)⁻¹ * B ω)
      ((L : ℂ)^2 * v) r a b =
      ((L : ℂ)^2)⁻¹ * ((C * referenceDensityTorusChiralityFlip v)^r * C) a b := by
  dsimp only
  rw [referenceDensityAlternatingChain_volume L hL,
    referenceDensityAlternatingChain_eq_matrixPower]
  rfl

end TiltedIsing.Impl.RG
