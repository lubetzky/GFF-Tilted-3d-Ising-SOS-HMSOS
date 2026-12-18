-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleDecomposition
public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleUniform

/-! # The ultraviolet bubble increment as an outer shell rectangle -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The difference of two zero-transfer bubbles is the sum over the two
outer blocks of their nested shell rectangles. The common infrared endpoint
is any scale on which the cutoff vanishes. -/
theorem referenceLatticeTorusBubble_zero_sub_eq_outer_shellBlocks
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (M : ℤ) (H N : ℕ) (hM : M ≤ 0) (hHN : H ≤ N)
    (ω : Bool)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0) :
    referenceLatticeTorusBubble χ B hB N ω 0 -
      referenceLatticeTorusBubble χ B hB H ω 0 =
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) +
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) := by
  have hMH : M ≤ (H : ℤ) := hM.trans (Int.natCast_nonneg H)
  have hMN : M ≤ (N : ℤ) := hM.trans (Int.natCast_nonneg N)
  have hsub : Finset.Icc (M + 1) (H : ℤ) ⊆ Finset.Icc (M + 1) (N : ℤ) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
      (Finset.mem_Icc.mp hx).2.trans (Int.ofNat_le.mpr hHN)⟩
  rw [referenceLatticeTorusBubble_eq_shellRectangle_of_lower_zero χ B hB M N hMN ω 0 hz,
    referenceLatticeTorusBubble_eq_shellRectangle_of_lower_zero χ B hB M H hMH ω 0 hz,
    ← referenceLattice_zeroShellRectangle_stable χ B hB M H N hHN ω]
  exact referenceLattice_shellRectangle_sub _ _ hsub _

/-- The combined outer shell blocks tend uniformly to zero over dilations
of a compact unit-determinant shape family. No individual block is asserted
to vanish. -/
theorem referenceLattice_zeroBubble_outer_shellBlocks_uniform_small
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, |B.det| = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ (M : ℤ), M ≤ 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ ω : Bool,
      ‖(∑ h ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0) +
        (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ),
            referenceLatticeFiniteShellPairBubble χ (t • B) hB N h j ω 0)‖ < ε := by
  obtain ⟨H₀, hH₀⟩ := referenceLatticeTorusBubble_zero_uniform_cauchy χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω
  rw [← referenceLatticeTorusBubble_zero_sub_eq_outer_shellBlocks χ (t • B)
    hB M H N hM hHN ω hz]
  have h := hH₀ H N hH hHN B hBK t ht hB ω
  rw [dist_eq_norm, norm_sub_rev] at h
  exact h

end TiltedIsing.Impl.RG
