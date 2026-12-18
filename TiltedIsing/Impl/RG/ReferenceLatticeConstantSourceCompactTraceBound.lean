-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceTraceLimit
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceTraceBound
import Mathlib.Tactic

/-! # Compact-shape determinant bound from trace estimates -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A uniform fourth-power estimate, together with the compact quadratic trace
bound, controls the finite determinant uniformly in the cutoff and shape. -/
theorem referenceLatticeConstantSourceFactor_compact_bound_of_fourth
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (A : ℝ)
    (hfour : ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool),
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
        Real.exp (C * ‖z‖ ^ 2 + A * ‖z‖ ^ 4) := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_torusBubble_uniformBound χ K hK hdet hvol
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK hB N ω z
  have hb := hc B hBK 1 (by norm_num) (by simpa using hB) N ω 0
  simp only [one_smul] at hb
  have ht : ‖∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2‖ ≤ C := by
    have heq := referenceLattice_quadratic_trace_eq_volume_mul_bubble χ B hB N ω
    simp only [hvol B hBK, Complex.ofReal_one, one_mul] at heq
    rw [← heq] at hb
    simpa only [referenceLatticePropagatorMultiplier, referenceLatticeRawPropagatorMultiplier] using hb
  have htrace :
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        (-2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re +
          ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4)) ≤
        2 * C * ‖z‖ ^ 2 + A * ‖z‖ ^ 4 := by
    have hre : -(z ^ 2 * ∑ k : ReferenceLatticeRetainedMode χ B hB N,
        referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2).re ≤ ‖z‖ ^ 2 * C := by
      calc
        _ ≤ ‖z ^ 2 * ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2‖ :=
            (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ = ‖z‖ ^ 2 * ‖∑ k : ReferenceLatticeRetainedMode χ B hB N,
          referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2‖ := by rw [norm_mul, norm_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    have hf := hfour B hBK hB N ω
    have hf' := mul_le_mul_of_nonneg_left hf (pow_nonneg (norm_nonneg z) 4)
    have hs : (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re) =
        (z ^ 2 * ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2).re := by
      rw [Finset.mul_sum]
      simp only [mul_pow]
      change (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        Complex.reAddGroupHom (z ^ 2 * referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2)) =
        Complex.reAddGroupHom (∑ k : ReferenceLatticeRetainedMode χ B hB N,
          z ^ 2 * referenceLatticePropagatorMultiplier χ B hB N ω k ^ 2)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    have hs' := hs
    simp only [mul_pow] at hs'
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, norm_mul, mul_pow]
    rw [hs']
    nlinarith
  exact (referenceLatticeConstantSourceFactor_norm_four_le_exp_trace χ B hB N ω z).trans
    (Real.exp_le_exp.mpr htrace)

/-- On every fixed source disc, a uniform fourth-power trace estimate gives
quadratic exponential growth with a constant common to the shape family. -/
theorem referenceLatticeConstantSourceFactor_disc_bound_of_fourth
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (A : ℝ) (hA : 0 ≤ A)
    (hfour : ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool),
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ A)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖z‖ ≤ R →
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ :=
    referenceLatticeConstantSourceFactor_compact_bound_of_fourth χ K hK hdet hvol A hfour
  refine ⟨C + A * R ^ 2, by positivity, ?_⟩
  intro B hBK hB N ω z hz
  apply (hc B hBK hB N ω z).trans
  apply Real.exp_le_exp.mpr
  have hs : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hA (sq_nonneg ‖z‖))
  nlinarith [sq_nonneg ‖z‖]

end TiltedIsing.Impl.RG
