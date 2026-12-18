-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernel
import Mathlib.Tactic

/-! # Rooted quartic localization in the native order

The sign of each permutation is applied before summing placements. The
first position is zero. Each other position is summed with the same
centered-lift convention as the quadratic Fourier interpolation. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The leg word in (6.33), with the first position fixed and field labels
permuted relative to the order ψ₁ψ₂ψ₃ψ₄. -/
def localizedQuarticWord (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) : Fin 4 → Leg :=
  fun i => (![0, x₂, x₃, x₄] i, σ i)

/-- The phased signed term of (6.33) applied to the actual kernel. -/
noncomputable def quarticPermutationTerm (n : ℕ) (V : Alg (pairCount n))
    (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  let w := localizedQuarticWord x₂ x₃ x₄ σ
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * phaseStrippedKernel n V w *
    ∏ i, fermiPhase (w i).2 (w i).1

/-- The regulated mass-zero quartic extraction in (6.33), rooted at zero. -/
noncomputable def ell (n : ℕ) (V : Alg (pairCount n)) : ℂ :=
  ∑ x₂ ∈ relativePositions n, ∑ x₃ ∈ relativePositions n, ∑ x₄ ∈ relativePositions n,
    liftWeight n x₂ * liftWeight n x₃ * liftWeight n x₄ *
      ∑ σ : Equiv.Perm (Fin 4), quarticPermutationTerm n V x₂ x₃ x₄ σ

private theorem bareHigher_coord_four (n : ℕ) (v : ℝ)
    (S : Finset (Fin (4 * pairCount n))) (hS : S.card = 4) :
    (TwoBlock.basis (pairCount n)).coord S (bareHigher n v) = 0 := by
  classical
  unfold bareHigher
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro horizontal _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).1
  split_ifs
  · unfold contourVertex
    rw [map_smul, word_coord_eq_zero_of_card_ne _ S (by omega), smul_zero]
  · exact map_zero _

theorem phaseStrippedKernel_bareHigher_four (n : ℕ) (v : ℝ) (w : Fin 4 → Leg) :
    phaseStrippedKernel n (bareHigher n v) w = 0 := by
  classical
  unfold phaseStrippedKernel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with h
  · rw [bareHigher_coord_four n v S h, zero_mul]
  · rfl

/-- The higher-degree contours are present in the bare action, with zero
initial localization to a quartic in (6.33). -/
theorem ell_bareHigher (n : ℕ) (v : ℝ) : ell n (bareHigher n v) = 0 := by
  simp [ell, quarticPermutationTerm, phaseStrippedKernel_bareHigher_four]

end TiltedIsing.Impl.Reference.GMT17Native
