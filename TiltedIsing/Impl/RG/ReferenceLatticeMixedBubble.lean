-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The mixed lower-cutoff propagator formed by summing shell scales `M < h ≤ N`. -/
noncomputable def referenceLatticeMixedCutoffPropagator (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (M : ℤ) (N : ℕ)
    (chirality : Bool) (k : ℤ × ℤ) : ℂ :=
  ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
    referenceLatticeTorusShellPropagator χ B h chirality k

/-- The mixed lower-cutoff torus bubble with independent lower scales `M` and `M'`. -/
noncomputable def referenceLatticeMixedCutoffBubble (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ) : ℂ :=
  (referenceLatticeVolume B : ℂ)⁻¹ *
    ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeMixedCutoffPropagator χ B M N chirality (k.1 + p) *
        referenceLatticeMixedCutoffPropagator χ B M' N chirality k.1

/-- Expanding both mixed propagators writes the mixed bubble as the finite sum of its shell-pair
bubbles. This is the algebraic starting point for the three-case estimate.
-/
theorem referenceLatticeMixedCutoffBubble_eq_sum_shellPairs (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ) :
    referenceLatticeMixedCutoffBubble χ B hB N M M' chirality p =
      ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        ∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
          referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p := by
  classical
  unfold referenceLatticeMixedCutoffBubble referenceLatticeFiniteShellPairBubble
  simp only [referenceLatticeMixedCutoffPropagator]
  let S := Finset.Icc (M + 1) (N : ℤ)
  let S' := Finset.Icc (M' + 1) (N : ℤ)
  have hprod (k : ReferenceLatticeRetainedMode χ B hB N) :
      (∑ h ∈ S, referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p)) *
        (∑ h' ∈ S', referenceLatticeTorusShellPropagator χ B h' chirality k.1) =
      ∑ h ∈ S, ∑ h' ∈ S',
        referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
          referenceLatticeTorusShellPropagator χ B h' chirality k.1 := by
    rw [Finset.sum_mul_sum]
  have hreorder :
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ∑ h ∈ S, ∑ h' ∈ S',
          referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
            referenceLatticeTorusShellPropagator χ B h' chirality k.1) =
      ∑ h ∈ S, ∑ h' ∈ S',
        ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
            referenceLatticeTorusShellPropagator χ B h' chirality k.1 := by
    calc
      _ = ∑ h ∈ S, ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          ∑ h' ∈ S',
            referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
              referenceLatticeTorusShellPropagator χ B h' chirality k.1 := by
                exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h hh
        exact Finset.sum_comm
  calc
    _ = (referenceLatticeVolume B : ℂ)⁻¹ *
        ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          ∑ h ∈ S, ∑ h' ∈ S',
            referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
              referenceLatticeTorusShellPropagator χ B h' chirality k.1 := by
          congr 1
          apply Fintype.sum_congr
          intro k
          exact hprod k
    _ = (referenceLatticeVolume B : ℂ)⁻¹ *
        ∑ h ∈ S, ∑ h' ∈ S',
          ∑ k : ReferenceLatticeRetainedMode χ B hB N,
            referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
              referenceLatticeTorusShellPropagator χ B h' chirality k.1 := by
          rw [hreorder]
    _ = _ := by simp [S, S', Finset.mul_sum]

/-- The mixed bubble is bounded by the sum of the geometric shell-pair majorants. -/
theorem referenceLattice_compact_mixedBubble_norm_le_shell_sum
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • B).det ≠ 0)
        (N : ℕ) (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeMixedCutoffBubble χ (t • B) hB N M M' chirality p‖ ≤
        ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
          ∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
            C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := referenceLattice_compact_shellPair_norm_le K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hB t ht χ hd N M M' chirality p
  rw [referenceLatticeMixedCutoffBubble_eq_sum_shellPairs]
  calc
    _ ≤ ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        ‖∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
          referenceLatticeFiniteShellPairBubble χ (t • B) hd N h h' chirality p‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h hh
      calc
        _ ≤ ∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
            ‖referenceLatticeFiniteShellPairBubble χ (t • B) hd N h h' chirality p‖ := norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro h' hh'
          exact hbound B hB t ht χ hd N h h' chirality p

end TiltedIsing.Impl.RG
