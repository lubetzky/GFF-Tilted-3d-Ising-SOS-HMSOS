-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVIntermediateMesh
import Mathlib.Tactic

/-! # Compact-shape shell estimates at every scale -/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Shell kernels are bounded uniformly in the cutoff, position, dilation, and
compact nonsingular shape, with their natural scale factor. -/
theorem referenceLattice_shell_compact_all_scale_position_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h : ℤ, h ≤ N → ∀ ω x,
      ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x‖ ≤ C * (2 : ℝ)^h := by
  obtain ⟨a, ha, hs⟩ := referenceLattice_compact_dilated_shell_all_positions_bound_up_to χ K hK hdet
  obtain ⟨b, D, hb, hD, hl⟩ := referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  obtain ⟨E, hE, he⟩ := hs (a / b) (by positivity)
  obtain ⟨c, hc, hg⟩ := referenceLattice_compact_active_shell_scale_lower K hK hdet
  let C := max D (E * max 1 ((c*a)⁻¹ ^ 2))
  have hC : 0 < C := lt_of_lt_of_le hD (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N h hh ω x
  by_cases hm : 1 ≤ (2 : ℝ)^h * (t*b)
  · exact (hl B hBK t ht h hm ω x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm' : (2 : ℝ)^h * (t*a) ≤ a / b := by
      apply (le_div_iff₀ hb).2
      have hm'' : (2 : ℝ)^h * (t*b) ≤ 1 := le_of_not_ge hm
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hm'')]
    by_cases hactive : ∃ k, referenceLatticeTorusShellCutoff χ (t • B) h k ≠ 0
    · obtain ⟨k, hk⟩ := hactive
      have hgap := hg B hBK t ht χ h k hk
      have hx : 0 < (2 : ℝ)^h * (t*a) := by positivity
      have hca : 0 < c*a := by positivity
      have hlow : c*a ≤ (2 : ℝ)^h * (t*a) := by nlinarith
      have hinv : ((2 : ℝ)^h * (t*a))⁻¹ ≤ (c*a)⁻¹ :=
        (inv_le_inv₀ hx hca).2 hlow
      have hsq : (((2 : ℝ)^h * (t*a))⁻¹)^2 ≤ ((c*a)⁻¹)^2 :=
        pow_le_pow_left₀ (le_of_lt (inv_pos.mpr hx)) hinv 2
      calc
        _ ≤ E * (2 : ℝ)^h / ((2 : ℝ)^h * (t*a))^2 := he B hBK t ht h hm' ω x
        _ = (E * (2 : ℝ)^h) * (((2 : ℝ)^h * (t*a))⁻¹)^2 := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ (E * (2 : ℝ)^h) * ((c*a)⁻¹)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ C * (2 : ℝ)^h := by
          have hmax := le_max_right (1 : ℝ) ((c*a)⁻¹ ^ 2)
          have hmax' : E * max 1 ((c*a)⁻¹ ^ 2) ≤ C := le_max_right _ _
          nlinarith [mul_nonneg (mul_pos hE (by positivity : 0 < (2 : ℝ)^h)).le (sub_nonneg.mpr hmax),
            mul_nonneg (show 0 ≤ (2 : ℝ)^h by positivity) (sub_nonneg.mpr hmax')]
    · have hz : ∀ k, referenceLatticeTorusShellCutoff χ (t • B) h k = 0 := by
        intro k
        by_contra hk
        exact hactive ⟨k, hk⟩
      rw [referenceLattice_shellImageKernel_eq_zero_of_inactive χ (t • B) hB N h hh hz ω x, norm_zero]
      positivity

/-- Occurrence covariances inherit the all-scale compact-shape shell bound. -/
theorem referenceLatticeUVOccurrenceCovariance_compact_all_scale_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h : ℤ), h ≤ N → ∀ {r qn : ℕ}
      (c c' : ReferenceUVBareSlot r qn → Bool)
      (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn),
      ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ (t • B) hB N)
        (referenceLatticeModeMomentum (t • B))
        (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum (t • B)) h)
        c c' x y i j‖ ≤ C * (2 : ℝ)^h := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_shell_compact_all_scale_position_bound χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N h hh r qn c c' x y i j
  rw [referenceLatticeUVOccurrenceCovariance_shell_eq_image χ (t • B) hB N h hh]
  split_ifs
  · exact hb B hBK t ht hB N h hh (c i) (y j - x i)
  · simp only [norm_zero]
    positivity

/-- A finite band has a compact-shape bound at every scale. -/
theorem referenceLatticeUVOccurrenceCovariance_band_compact_all_scale_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ (N : ℕ) (h₀ : ℤ) (n : ℕ),
      (∀ k ∈ Finset.range n, h₀ + (k : ℤ) ≤ N) →
      ∀ {r qn : ℕ} (c c' : ReferenceUVBareSlot r qn → Bool)
      (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn),
      ‖referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ (t • B) hB N)
        (referenceLatticeModeMomentum (t • B))
        (fun ω k => referenceLatticeScalePropagator χ (referenceLatticeModeMomentum (t • B))
          (h₀ + (n : ℤ) - 1) ω k - referenceLatticeScalePropagator χ
          (referenceLatticeModeMomentum (t • B)) (h₀ - 1) ω k) c c' x y i j‖ ≤
        ∑ k ∈ Finset.range n, C * (2 : ℝ) ^ (h₀ + (k : ℤ)) := by
  obtain ⟨C, hC, hb⟩ := referenceLattice_shell_compact_all_scale_position_bound χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N h₀ n hN r qn c c' x y i j
  apply referenceLatticeUVOccurrenceCovariance_band_norm_le χ (t • B) hB N h₀ n hN
    c c' x y i j (fun k => C * (2 : ℝ) ^ (h₀ + (k : ℤ)))
  · intro k hk
    exact hb B hBK t ht hB N _ (hN k hk) (c i) (y j - x i)
  · intro k hk
    positivity

end TiltedIsing.Impl.RG
