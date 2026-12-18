-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSharpAnnulus
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceComplexAbel
import Mathlib.Tactic

/-! # Comparing sharp and smooth quadratic traces -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- If two finite trace weights differ only on a bounded annulus and by at
most one there, their traces differ by at most the absolute annular mass. -/
theorem referenceLattice_trace_difference_le_annulus
    {ι : Type*} (s t : Finset ι) (a u v : ι → ℂ)
    (heq : ∀ i ∈ s, i ∉ t → u i = v i)
    (hdiff : ∀ i ∈ s, i ∈ t → ‖u i - v i‖ ≤ 1) :
    ‖(∑ i ∈ s, u i * a i) - ∑ i ∈ s, v i * a i‖ ≤
      ∑ i ∈ t, ‖a i‖ := by
  rw [← Finset.sum_sub_distrib]
  have he : (∑ i ∈ s, (u i * a i - v i * a i)) =
      ∑ i ∈ s ∩ t, (u i * a i - v i * a i) := by
    symm
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro i hi hn
    have hit : i ∉ t := by simpa [hi] using hn
    rw [heq i hi hit, sub_self]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s ∩ t, ‖a i‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨his, hit⟩ := Finset.mem_inter.mp hi
      rw [← sub_mul, norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hdiff i his hit) (norm_nonneg (a i))
    _ ≤ ∑ i ∈ t, ‖a i‖ := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right (fun _ _ _ => norm_nonneg _)

/-- Trace weights that agree away from a fixed-ratio momentum annulus have
uniformly bounded differences across a compact family of lattices. -/
theorem referenceLattice_compact_trace_difference_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ), 1 ≤ R → ∀ (s t : Finset (ℤ × ℤ)) (u v : (ℤ × ℤ) → ℂ),
      (∀ k ∈ t, R ≤ momentumNorm (referenceLatticeModeMomentum B k) ∧
        momentumNorm (referenceLatticeModeMomentum B k) ≤ 4 * R) →
      (∀ k ∈ s, k ∉ t → u k = v k) →
      (∀ k ∈ s, k ∈ t → ‖u k - v k‖ ≤ 1) →
      ‖(∑ k ∈ s, u k * referenceLatticeUncutMultiplier B ω k ^ 2) -
        ∑ k ∈ s, v k * referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_uncut_annulus_bound K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB ω R hR s t u v ht he hd
  apply (referenceLattice_trace_difference_le_annulus s t
    (fun k => referenceLatticeUncutMultiplier B ω k ^ 2) u v he hd).trans
  simpa only [norm_pow] using hc B hBK hB ω R hR t ht

end TiltedIsing.Impl.RG
