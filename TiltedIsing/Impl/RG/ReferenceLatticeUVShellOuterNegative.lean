-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellIntervalReindex
import Mathlib.Tactic

/-! # Negative-shell contribution to the outer rectangle -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Both orderings of the negative-shell part of the outer rectangle have
uniformly small centered Gaussian mass. -/
theorem referenceLatticeTorusShellPair_outer_negative_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M ≤ 0 → ∀ ω ν : Bool,
      (∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (-1),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
                (QuotientAddGroup.mk x)‖ₑ) +
      (∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (-1),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) j h ω ν
                (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨H₀, hH₀⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_negative_selected_interval_tail_small χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM ω ν
  rw [referenceLattice_outer_shell_interval M H N hM hHN]
  simp_rw [referenceLattice_high_shell_sum_reindex H N hHN]
  have hs : Finset.range (N-H) ⊆ Finset.range (N-H+1) := by
    exact Finset.range_mono (by omega)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
    hH₀ (H+1) (by omega) B hBK t ht hB (N-H) M hM ω ν
      (Finset.range (N-H)) (Finset.range (N-H)) hs hs

end TiltedIsing.Impl.RG
