-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPairSymmetry
import Mathlib.Tactic

/-! # Two-sided high-scale Gaussian shell budget -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Both shell orderings have a uniformly small combined high-scale budget. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_twoSided_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ,
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) (n+M) j ω ν
              (QuotientAddGroup.mk x)‖ₑ) +
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) j (n+M) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨M₁, h₁⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_chirality_tail_small χ K hK hdet
      (ε / 2) (by linarith)
  obtain ⟨M₂, h₂⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_chirality_tail_small_swap χ K hK hdet
      (ε / 2) (by linarith)
  refine ⟨max M₁ M₂, ?_⟩
  intro M hM B hBK t ht hB N
  have ha := h₁ M (le_trans (le_max_left _ _) hM) B hBK t ht hB N
  have hb := h₂ M (le_trans (le_max_right _ _) hM) B hBK t ht hB N
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add ha hb
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith)]
      · congr 1 <;> ring
      · linarith

end TiltedIsing.Impl.RG
