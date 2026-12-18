-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPosition
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPositionBounds
import Mathlib.Tactic

/-! # Uniform occurrence bounds for ultraviolet shells -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- On a compact family of nonsingular shapes, every occurrence covariance in
an ultraviolet shell has the same large-mesh bound, independently of the cutoff,
chirality labels, and positions. -/
theorem referenceLatticeUVOccurrenceCovariance_compact_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h : ℤ), h ≤ N →
      1 ≤ (2 : ℝ) ^ h * (t * a) → ∀ {r qn : ℕ}
      (c c' : ReferenceUVBareSlot r qn → Bool)
      (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn),
      ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ (t • B) hB N)
        (referenceLatticeModeMomentum (t • B))
        (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h)
        c c' x y i j‖ ≤ C * (2 : ℝ) ^ h := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h hh hm r qn c c' x y i j
  rw [referenceLatticeUVOccurrenceCovariance_shell_eq_image χ (t • B) hB N h hh]
  split_ifs
  · exact hb B hBK t ht h hm (c i) (y j - x i)
  · simp only [norm_zero]
    positivity

/-- The complementary small-mesh occurrence bound retains the explicit
volume-dependent mesh factor. -/
theorem referenceLatticeUVOccurrenceCovariance_compact_small_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h : ℤ), h ≤ N →
      (2 : ℝ) ^ h * (t * a) ≤ 1 → ∀ {r qn : ℕ}
      (c c' : ReferenceUVBareSlot r qn → Bool)
      (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn),
      ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ (t • B) hB N)
        (referenceLatticeModeMomentum (t • B))
        (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h)
        c c' x y i j‖ ≤ C * (2 : ℝ) ^ h / ((2 : ℝ) ^ h * (t * a)) ^ 2 := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h hh hm r qn c c' x y i j
  rw [referenceLatticeUVOccurrenceCovariance_shell_eq_image χ (t • B) hB N h hh]
  split_ifs
  · exact hb B hBK t ht h hm (c i) (y j - x i)
  · simp only [norm_zero]
    positivity

/-- A finite band inherits the sum of any uniform shell bounds. -/
theorem referenceLatticeUVOccurrenceCovariance_band_norm_le
    {r qn : ℕ} (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h₀ : ℤ) (n : ℕ)
    (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (c c' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn)
    (M : ℕ → ℝ) (hM : ∀ k ∈ Finset.range n,
      ‖referenceLatticeTorusShellImageKernel χ B (h₀ + (k : ℤ))
        (c i) (y j - x i)‖ ≤ M k) (hM₀ : ∀ k ∈ Finset.range n, 0 ≤ M k) :
    ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (fun ω k => referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B)
        (h₀ + (n : ℤ) - 1) ω k - referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ - 1) ω k) c c' x y i j‖ ≤
      ∑ k ∈ Finset.range n, M k := by
  rw [referenceLatticeUVOccurrenceCovariance_band_eq_images χ B hB N h₀ n hbound]
  simp only [Matrix.of_apply]
  split_ifs
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum hM)
  · simp only [norm_zero]
    exact Finset.sum_nonneg hM₀

/-- A band whose shells are all in the large-mesh regime has a common
compact-shape bound, uniform in the cutoff and occurrence positions. -/
theorem referenceLatticeUVOccurrenceCovariance_band_compact_large_mesh_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h₀ : ℤ) (n : ℕ),
      (∀ k ∈ Finset.range n, h₀ + (k : ℤ) ≤ N) →
      (∀ k ∈ Finset.range n, 1 ≤ (2 : ℝ) ^ (h₀ + (k : ℤ)) * (t * a)) →
      ∀ {r qn : ℕ} (c c' : ReferenceUVBareSlot r qn → Bool)
      (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn),
      ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ (t • B) hB N)
        (referenceLatticeModeMomentum (t • B))
        (fun ω k => referenceLatticeScalePropagator χ (referenceLatticeModeMomentum (t • B))
          (h₀ + (n : ℤ) - 1) ω k - referenceLatticeScalePropagator χ
          (referenceLatticeModeMomentum (t • B)) (h₀ - 1) ω k) c c' x y i j‖ ≤
        ∑ k ∈ Finset.range n, C * (2 : ℝ) ^ (h₀ + (k : ℤ)) := by
  obtain ⟨a, C, ha, hC, hb⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  refine ⟨a, C, ha, hC, ?_⟩
  intro B hBK t ht hB N h₀ n hN hm r qn c c' x y i j
  apply referenceLatticeUVOccurrenceCovariance_band_norm_le χ (t • B) hB N h₀ n hN
    c c' x y i j (fun k => C * (2 : ℝ) ^ (h₀ + (k : ℤ)))
  · intro k hk
    exact hb B hBK t ht _ (hm k hk) (c i) (y j - x i)
  · intro k hk
    positivity

end TiltedIsing.Impl.RG
