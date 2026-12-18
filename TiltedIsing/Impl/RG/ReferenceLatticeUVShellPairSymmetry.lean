-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianTailLimit

/-! # Symmetry of the Gaussian shell-pair budget -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- Exchanging both shell labels leaves the descended product unchanged. -/
theorem referenceLatticeTorusShellPair_swap
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) :
    referenceLatticeTorusShellPair χ B h j ω ν =
      referenceLatticeTorusShellPair χ B j h ν ω := by
  funext x
  induction x using Quotient.inductionOn with
  | h x =>
    change referenceLatticeTorusShellImageKernel χ B h ω x *
      referenceLatticeTorusShellImageKernel χ B j ν x =
      referenceLatticeTorusShellImageKernel χ B j ν x *
      referenceLatticeTorusShellImageKernel χ B h ω x
    exact mul_comm _ _

/-- The Gaussian budget is invariant under simultaneous exchange of shell
and chirality labels. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_integral_swap
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (h j : ℤ) (ω ν : Bool) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeCenteredGaussianWeight B x *
        ‖referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)‖ₑ) =
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeCenteredGaussianWeight B x *
        ‖referenceLatticeTorusShellPair χ B j h ν ω (QuotientAddGroup.mk x)‖ₑ) := by
  rw [referenceLatticeTorusShellPair_swap χ B h j ω ν]

/-- The same uniform high-scale estimate holds when the second shell
has the larger scale. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_chirality_tail_small_swap
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ,
      (∑ ω : Bool, ∑ ν : Bool, ∑ n ∈ Finset.range (N+1),
        ∑ j ∈ Finset.range (n+M+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) j (n+M) ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨M₀, H⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_chirality_tail_small χ K hK hdet ε hε
  refine ⟨M₀, ?_⟩
  intro M hM B hBK t ht hB N
  have hs := H M hM B hBK t ht hB N
  apply le_trans ?_ hs
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro ν hν
  apply Finset.sum_congr rfl
  intro ω hω
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro j hj
  exact referenceLatticeTorusShellPair_centeredGaussian_integral_swap χ (t • B) hB _ _ _ _

end TiltedIsing.Impl.RG
