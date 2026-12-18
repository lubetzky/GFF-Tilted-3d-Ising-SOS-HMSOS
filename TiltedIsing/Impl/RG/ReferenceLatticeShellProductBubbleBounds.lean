-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductFiniteImages
public import TiltedIsing.Impl.RG.ReferenceLatticeShellDifference

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- At zero transfer the finite shell-pair bubble is the normalized
retained mixed-shell trace. -/
theorem referenceLattice_shellPairBubble_zero_eq_trace
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h j : ℤ) (chirality : Bool) :
    referenceLatticeFiniteShellPairBubble χ B hB N h j chirality 0 =
      (∑ p ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality p *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j chirality p) /
          (referenceLatticeVolume B : ℂ) := by
  classical
  letI : Fintype {p // p ∈ referenceLatticeRetainedModeSet χ B N} :=
    (referenceLatticeRetainedModeSet_finite χ B hB N).fintype
  unfold referenceLatticeFiniteShellPairBubble
  simp only [add_zero, referenceLatticeTorusShellPropagator, div_eq_inv_mul]
  congr 1
  symm
  apply Finset.sum_bij (fun p hp => (⟨p, by simpa using hp⟩ :
    ReferenceLatticeRetainedMode χ B hB N))
  · intro p hp
    exact Finset.mem_univ _
  · intro p hp q hq he
    exact congrArg Subtype.val he
  · intro p hp
    refine ⟨p.1, ?_, ?_⟩
    · simpa using p.2
    · exact Subtype.ext rfl
  · intro p hp
    rfl

/-- Nearby zero-transfer shell bubbles have rapid decay once the shell
scale is large relative to the period lattice. -/
theorem referenceLattice_compact_zeroShellPair_rapid_bound
    (χ : ReferenceLatticeProfile) (J : Finset ℤ) {k : ℕ} (hk : 2 < k)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (hBt : (t • B).det ≠ 0) (N : ℕ) (h j : ℤ), h ≤ N → j - h ∈ J →
      ∀ chirality : Bool,
      ‖referenceLatticeFiniteShellPairBubble χ (t • B) hBt N h j chirality 0‖ ≤
      (C / ((2 : ℝ) ^ h * (t * a)) ^ k) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          (momentumNorm ((n.1.1 : ℝ), (n.1.2 : ℝ)))⁻¹ ^ k := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_shellProduct_compact_trace_bound χ J hk K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hB t ht hBt N h j hh hj chirality
  rw [referenceLattice_shellPairBubble_zero_eq_trace]
  exact hb B hB t ht hBt N h j hh hj chirality

end TiltedIsing.Impl.RG
