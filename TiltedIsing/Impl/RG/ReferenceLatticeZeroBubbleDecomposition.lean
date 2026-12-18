-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroBubbleStability
public import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubbleDifference
public import TiltedIsing.Impl.RG.ReferenceLatticeShellLowRegion

/-! # Finite shell decomposition of the torus bubble -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A fixed infrared endpoint reconstructs every finite-cutoff torus bubble
as a rectangle of shell pairs. -/
theorem referenceLatticeTorusBubble_eq_shellRectangle_of_lower_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (M : ℤ) (N : ℕ) (hMN : M ≤ N) (ω : Bool) (p : ℤ × ℤ)
    (hz : ∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) M k = 0) :
    referenceLatticeTorusBubble χ B hB N ω p =
      ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
          referenceLatticeFiniteShellPairBubble χ B hB N h j ω p := by
  have hp (k : ℤ × ℤ) : referenceLatticeMixedCutoffPropagator χ B M N ω k =
      referenceLatticeRawPropagatorMultiplier χ B N ω k :=
    referenceLatticeMixedCutoffPropagator_eq_raw_of_lower_zero χ B M N hMN ω k (hz k)
  have heq : referenceLatticeMixedCutoffBubble χ B hB N M M ω p =
      referenceLatticeTorusBubble χ B hB N ω p := by
    simp only [referenceLatticeMixedCutoffBubble, referenceLatticeTorusBubble, hp]
  rw [← heq, referenceLatticeMixedCutoffBubble_eq_sum_shellPairs]

/-- On each fixed invertible torus one infrared endpoint works for all UV
cutoffs, momenta, and chiralities. -/
theorem referenceLatticeTorusBubble_exists_shellRectangle
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ M : ℤ, M ≤ 0 ∧ ∀ (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      referenceLatticeTorusBubble χ B hB N ω p =
        ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
          ∑ j ∈ Finset.Icc (M + 1) (N : ℤ),
            referenceLatticeFiniteShellPairBubble χ B hB N h j ω p := by
  obtain ⟨M, hM, hz⟩ := referenceLattice_exists_vanishing_lower_scale χ B hB
  refine ⟨M, hM, fun N ω p => ?_⟩
  exact referenceLatticeTorusBubble_eq_shellRectangle_of_lower_zero χ B hB M N
    (hM.trans (Int.natCast_nonneg N)) ω p hz

/-- For a fixed truncation square, its zero-transfer contribution is
independent of every UV cutoff above the truncation. -/
theorem referenceLattice_zeroShellRectangle_stable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (M : ℤ) (H N : ℕ) (hHN : H ≤ N) (ω : Bool) :
    (∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (H : ℤ),
        referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) =
    ∑ h ∈ Finset.Icc (M + 1) (H : ℤ),
      ∑ j ∈ Finset.Icc (M + 1) (H : ℤ),
        referenceLatticeFiniteShellPairBubble χ B hB H h j ω 0 := by
  apply referenceLatticeFiniteShellPairBubble_zero_sum_stable
  · intro h hh
    exact ((Finset.mem_Icc.mp hh).2).trans (Int.ofNat_le.mpr hHN)
  · intro h hh
    exact (Finset.mem_Icc.mp hh).2

/-- The difference of two nested finite rectangles splits into an outer row
block and an outer column block. -/
theorem referenceLattice_shellRectangle_sub (A E : Finset ℤ) (hAE : A ⊆ E)
    (f : ℤ → ℤ → ℂ) :
    (∑ h ∈ E, ∑ j ∈ E, f h j) - (∑ h ∈ A, ∑ j ∈ A, f h j) =
      (∑ h ∈ E \ A, ∑ j ∈ E, f h j) +
        ∑ h ∈ A, ∑ j ∈ E \ A, f h j := by
  have hout := Finset.sum_sdiff hAE (f := fun h => ∑ j ∈ E, f h j)
  have hin (h : ℤ) := Finset.sum_sdiff hAE (f := f h)
  have hs : (∑ h ∈ A, ∑ j ∈ E, f h j) =
      (∑ h ∈ A, ∑ j ∈ E \ A, f h j) + ∑ h ∈ A, ∑ j ∈ A, f h j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    exact (hin h).symm
  rw [← hout, hs]
  ring

end TiltedIsing.Impl.RG
