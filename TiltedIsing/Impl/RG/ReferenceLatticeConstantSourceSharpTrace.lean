-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSharpComparison
import Mathlib.Tactic

/-! # Uniform sharp quadratic trace -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A sharp disk trace is uniformly bounded when the finite summation set
contains the support of a comparable smooth ultraviolet cutoff. -/
theorem referenceLattice_compact_sharp_trace_bound_of_support
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ), 1 ≤ R → ∀ (N : ℕ),
      R ≤ referenceDensityPhysicalCutoffScale N →
      referenceDensityPhysicalCutoffScale N ≤ 2 * R →
      ∀ s : Finset (ℤ × ℤ),
      (∀ k, referenceLatticeCutoffMultiplier χ B N k ≠ 0 → k ∈ s) →
      ‖∑ k ∈ s, (if momentumNorm (referenceLatticeModeMomentum B k) ≤ R
          then (1 : ℂ) else 0) * referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  classical
  obtain ⟨A, hA, ha⟩ := referenceLattice_compact_sharp_smooth_trace_difference χ K hK hdet
  obtain ⟨D, hD, hd⟩ := referenceLattice_compact_torusBubble_uniformBound χ K hK hdet hvol
  refine ⟨A + D, by positivity, ?_⟩
  intro B hBK hB ω R hR N hRN hNR s hs
  let f : ℤ × ℤ → ℂ := fun k => referenceLatticeRawPropagatorMultiplier χ B N ω k ^ 2
  have hz : ∀ k ∉ s, f k = 0 := by
    intro k hk
    have hcut : referenceLatticeCutoffMultiplier χ B N k = 0 := by
      by_contra hc
      exact hk (hs k hc)
    simp [f, referenceLatticeRawPropagatorMultiplier_eq_zero χ B N ω hcut]
  have hsum : (∑ k ∈ s, f k) =
      ∑ k : ReferenceLatticeRetainedMode χ B hB N, f k.1 := by
    rw [referenceLatticeRetainedMode_sum_eq_tsum χ B hB N f]
    · exact (tsum_eq_sum hz).symm
    · intro k hk
      simp [f, referenceLatticeRawPropagatorMultiplier_eq_zero χ B N ω hk]
  have hb := hd B hBK 1 (by norm_num) (by simpa using hB) N ω 0
  simp only [one_smul] at hb
  have hbound : ‖∑ k ∈ s, f k‖ ≤ D := by
    rw [hsum, referenceLattice_quadratic_trace_eq_volume_mul_bubble]
    simpa only [hvol B hBK, Complex.ofReal_one, one_mul] using hb
  have hdiff := ha B hBK hB ω R (referenceDensityPhysicalCutoffScale N) hR hRN hNR s
  have heq : (∑ k ∈ s, ((χ.chi ((referenceDensityPhysicalCutoffScale N)⁻¹ •
      referenceLatticeModeMomentum B k)) ^ 2 : ℝ) * referenceLatticeUncutMultiplier B ω k ^ 2) =
      ∑ k ∈ s, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [f, referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut,
      referenceLatticeCutoffMultiplier, mul_pow, Complex.ofReal_pow]
  rw [heq] at hdiff
  have htri := norm_add_le
    ((∑ k ∈ s, (if momentumNorm (referenceLatticeModeMomentum B k) ≤ R
      then (1 : ℂ) else 0) * referenceLatticeUncutMultiplier B ω k ^ 2) - ∑ k ∈ s, f k)
    (∑ k ∈ s, f k)
  simp only [sub_add_cancel] at htri
  linarith

/-- The uncut quadratic trace over every complete sharp momentum disk is
uniformly bounded on a compact family of unit-volume shapes. -/
theorem referenceLattice_compact_sharp_trace_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (ω : Bool)
      (R : ℝ), 1 ≤ R → ∀ t : Finset (ℤ × ℤ),
      (∀ k, k ∈ t ↔ momentumNorm (referenceLatticeModeMomentum B k) ≤ R) →
      ‖∑ k ∈ t, referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_sharp_trace_bound_of_support χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK hB ω R hR t ht
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hR (show (1 : ℝ) < 2 by norm_num)
  let N := n + 1
  have hRN : R ≤ referenceDensityPhysicalCutoffScale N := by
    simpa [referenceDensityPhysicalCutoffScale, referenceDensityUVScale, N] using hn'.le
  have hNR : referenceDensityPhysicalCutoffScale N ≤ 2 * R := by
    simp only [referenceDensityPhysicalCutoffScale, referenceDensityUVScale, N, pow_succ]
    nlinarith
  let s := t ∪ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
  have hs : ∀ k, referenceLatticeCutoffMultiplier χ B N k ≠ 0 → k ∈ s := by
    intro k hk
    apply Finset.mem_union_right
    exact (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset.mpr hk
  have hb := hc B hBK hB ω R hR N hRN hNR s hs
  have he : (∑ k ∈ s, (if momentumNorm (referenceLatticeModeMomentum B k) ≤ R
      then (1 : ℂ) else 0) * referenceLatticeUncutMultiplier B ω k ^ 2) =
      ∑ k ∈ t, referenceLatticeUncutMultiplier B ω k ^ 2 := by
    calc
      _ = ∑ k ∈ t, (if momentumNorm (referenceLatticeModeMomentum B k) ≤ R
          then (1 : ℂ) else 0) * referenceLatticeUncutMultiplier B ω k ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_union_left)
        intro k hk hkt
        have hkR : ¬ momentumNorm (referenceLatticeModeMomentum B k) ≤ R := by
          intro h
          exact hkt ((ht k).2 h)
        simp [hkR]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [(ht k).1 hk]
  rwa [he] at hb

end TiltedIsing.Impl.RG
