-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPairTail
import Mathlib.Tactic

/-! # Selected high-scale shell-pair tails -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Arbitrary selections of lower shells in both orderings have uniformly
small centered Gaussian mass at high scales. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_selected_twoSided_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ,
      ∀ s₁ s₂ : Bool → Bool → ℕ → Finset ℕ,
      (∀ ω ν n, s₁ ω ν n ⊆ Finset.range (n+M+1)) →
      (∀ ω ν n, s₂ ω ν n ⊆ Finset.range (n+M+1)) →
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ s₁ ω ν n,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) +
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ s₂ ω ν n,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) j (n+M) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨M₀, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_twoSided_tail_small χ K hK hdet ε hε
  refine ⟨M₀, ?_⟩
  intro M hM B hBK t ht hB N s₁ s₂ hs₁ hs₂
  apply (add_le_add ?_ ?_).trans (H M hM B hBK t ht hB N)
  all_goals
    apply Finset.sum_le_sum
    intro ω _
    apply Finset.sum_le_sum
    intro ν _
    apply Finset.sum_le_sum
    intro n _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    first | exact hs₁ ω ν n | exact hs₂ ω ν n
    intros
    positivity

/-- The high-scale estimate also holds after selecting arbitrary upper scales
and arbitrary lower scales, independently in the two orderings. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_selected_scales_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ,
      ∀ u₁ u₂ : Bool → Bool → Finset ℕ,
      (∀ ω ν, u₁ ω ν ⊆ Finset.range (N+1)) →
      (∀ ω ν, u₂ ω ν ⊆ Finset.range (N+1)) →
      ∀ s₁ s₂ : Bool → Bool → ℕ → Finset ℕ,
      (∀ ω ν n, s₁ ω ν n ⊆ Finset.range (n+M+1)) →
      (∀ ω ν n, s₂ ω ν n ⊆ Finset.range (n+M+1)) →
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ u₁ ω ν, ∑ j ∈ s₁ ω ν n,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) +
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ u₂ ω ν, ∑ j ∈ s₂ ω ν n,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) j (n+M) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨M₀, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_selected_twoSided_tail_small χ K hK hdet ε hε
  refine ⟨M₀, ?_⟩
  intro M hM B hBK t ht hB N u₁ u₂ hu₁ hu₂ s₁ s₂ hs₁ hs₂
  apply (add_le_add ?_ ?_).trans (H M hM B hBK t ht hB N s₁ s₂ hs₁ hs₂)
  all_goals
    apply Finset.sum_le_sum
    intro ω _
    apply Finset.sum_le_sum
    intro ν _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    first | exact hu₁ ω ν | exact hu₂ ω ν
    intros
    positivity

end TiltedIsing.Impl.RG
