-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Below the transition scale, a sum of shell-pair differences is the negative
of the corresponding zero-transfer sum. This retains the cancellation between
nearby shells needed for the radial trace estimate. -/
theorem referenceLattice_shellDifference_lowRegion_eq_neg_zeroSum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (chirality : Bool) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p))
    (S : Finset ℤ) (T : ℤ → Finset ℤ)
    (hS : ∀ h ∈ S, h ≤ referenceLatticeBubbleTransitionScale B p - 2)
    (hT : ∀ h ∈ S, ∀ h' ∈ T h,
      h' ≤ referenceLatticeBubbleTransitionScale B p - 2) :
    (∑ h ∈ S, ∑ h' ∈ T h,
      (referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p -
       referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0)) =
    -(∑ h ∈ S, ∑ h' ∈ T h,
      referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0) := by
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro h' hh'
  rw [referenceLatticeFiniteShellPairBubble_zero_belowTransition χ B hB N h h'
    chirality p hp (hS h hh) (hT h hh h' hh')]
  simp

/-- At zero transfer, only shell pairs whose indices differ by at most two
contribute. This permits a nearby-shell sum to be recombined into a radial trace. -/
theorem referenceLattice_zeroShellSum_eq_nearby
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (chirality : Bool)
    (S : Finset ℤ) (T : ℤ → Finset ℤ) :
    (∑ h ∈ S, ∑ h' ∈ T h,
      referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0) =
    ∑ h ∈ S, ∑ h' ∈ (T h).filter (fun h' => h - 2 ≤ h' ∧ h' ≤ h + 2),
      referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0 := by
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h' hh'
  by_cases hn : h - 2 ≤ h' ∧ h' ≤ h + 2
  · simp [hn]
  · have hz := referenceLatticeFiniteShellPairBubble_zero_of_separated_zeroMomentum
        χ B hB N h h' chirality (by omega)
    simp [hz]

/-- The nearby contribution below the transition window is exactly the negative
zero-transfer trace over the same shell ranges. -/
theorem referenceLattice_nearShellDifference_lowRegion_eq_neg_zeroSum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (chirality : Bool) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceLatticePeriodicMomentum B p))
    (S : Finset ℤ) (T : ℤ → Finset ℤ)
    (hS : ∀ h ∈ S, h ≤ referenceLatticeBubbleTransitionScale B p - 4) :
    (∑ h ∈ S, ∑ h' ∈ (T h).filter (fun h' => h - 2 ≤ h' ∧ h' ≤ h + 2),
      (referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p -
       referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0)) =
    -(∑ h ∈ S, ∑ h' ∈ T h,
      referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality 0) := by
  rw [referenceLattice_shellDifference_lowRegion_eq_neg_zeroSum χ B hB N chirality p hp
    S (fun h => (T h).filter (fun h' => h - 2 ≤ h' ∧ h' ≤ h + 2))
    (by intro h hh; have := hS h hh; omega)
    (by
      intro h hh h' hh'
      have hn := (Finset.mem_filter.mp hh').2
      have hs := hS h hh
      omega)]
  exact congrArg Neg.neg (referenceLattice_zeroShellSum_eq_nearby χ B hB N chirality S T).symm

end TiltedIsing.Impl.RG
