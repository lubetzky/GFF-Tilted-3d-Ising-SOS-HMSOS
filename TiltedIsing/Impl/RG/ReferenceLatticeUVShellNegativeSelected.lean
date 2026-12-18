-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellNegativeReindex
import Mathlib.Tactic

/-! # Selected negative-shell tails -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Negative shell intervals remain uniformly small when the high shells are
selected independently in the two orderings. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_negative_selected_interval_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ M : ℤ, M ≤ 0 →
      ∀ ω ν : Bool, ∀ u₁ u₂ : Finset ℕ,
      u₁ ⊆ Finset.range (N+1) → u₂ ⊆ Finset.range (N+1) →
      (∑ n ∈ u₁, ∑ j ∈ Finset.Icc (M+1) (-1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+H) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) +
      (∑ n ∈ u₂, ∑ j ∈ Finset.Icc (M+1) (-1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) j (n+H) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨H₀, hH₀⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_negative_twoSided_tail_small χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB N M hM ω ν u₁ u₂ hu₁ hu₂
  simp_rw [referenceLattice_negative_shell_sum_reindex M hM]
  apply (add_le_add ?_ ?_).trans (hH₀ H hH B hBK t ht hB N ((-M-1).toNat) ω ν)
  all_goals
    apply Finset.sum_le_sum_of_subset_of_nonneg
    first | exact hu₁ | exact hu₂
    intros
    positivity

end TiltedIsing.Impl.RG
