-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductBubbleBounds

/-! # Ultraviolet stability of zero-transfer shell pairs -/

public section

namespace TiltedIsing.Impl.RG

/-- Once both ultraviolet cutoffs include the first shell, a zero-transfer shell
pair has the same value at either cutoff. -/
theorem referenceLatticeFiniteShellPairBubble_zero_stable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N M : ℕ) (h j : ℤ) (hN : h ≤ N) (hM : h ≤ M) (ω : Bool) :
    referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0 =
      referenceLatticeFiniteShellPairBubble χ B hB M h j ω 0 := by
  rw [referenceLattice_shellPairBubble_zero_eq_trace,
    referenceLattice_shellPairBubble_zero_eq_trace,
    referenceLattice_shellProduct_finite_images χ B hB N h j hN ω,
    referenceLattice_shellProduct_finite_images χ B hB M h j hM ω]

end TiltedIsing.Impl.RG

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Any finite family of zero-transfer shell pairs is unchanged when the
cutoff is raised past every first shell in the family. -/
theorem referenceLatticeFiniteShellPairBubble_zero_sum_stable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N M : ℕ) (S : Finset ℤ) (T : ℤ → Finset ℤ) (ω : Bool)
    (hN : ∀ h ∈ S, h ≤ N) (hM : ∀ h ∈ S, h ≤ M) :
    (∑ h ∈ S, ∑ j ∈ T h, referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) =
      ∑ h ∈ S, ∑ j ∈ T h, referenceLatticeFiniteShellPairBubble χ B hB M h j ω 0 := by
  classical
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  exact referenceLatticeFiniteShellPairBubble_zero_stable χ B hB N M h j
    (hN h hh) (hM h hh) ω

/-- A finite zero-transfer shell sum is eventually constant as the UV cutoff
is removed. -/
theorem referenceLatticeFiniteShellPairBubble_zero_sum_tendsto
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (M : ℕ) (S : Finset ℤ) (T : ℤ → Finset ℤ) (ω : Bool)
    (hM : ∀ h ∈ S, h ≤ M) :
    Tendsto (fun N : ℕ => ∑ h ∈ S, ∑ j ∈ T h,
      referenceLatticeFiniteShellPairBubble χ B hB N h j ω 0) atTop
      (𝓝 (∑ h ∈ S, ∑ j ∈ T h,
        referenceLatticeFiniteShellPairBubble χ B hB M h j ω 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop M] with N hN
  symm
  apply referenceLatticeFiniteShellPairBubble_zero_sum_stable χ B hB N M S T ω
  · intro h hh
    exact (hM h hh).trans (Int.ofNat_le.mpr hN)
  · exact hM

end TiltedIsing.Impl.RG
