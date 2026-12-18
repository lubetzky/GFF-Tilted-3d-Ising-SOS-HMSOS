-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceDyadic
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceTraceBound
import Mathlib.Tactic

/-! # Small-multiplier determinant remainder -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The fourth-order remainder from modes with scaled multiplier at most one
is bounded quadratically in the source, uniformly over a compact shape family. -/
theorem referenceLattice_compact_scaled_smallMultiplier_fourth_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (z : ℂ),
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4) ≤ D * ‖z‖ ^ 2 := by
  obtain ⟨D, hD, hd⟩ :=
    referenceLattice_compact_smallMultiplier_fourth_quadratic_bound χ K hK hdet
  refine ⟨D, hD, ?_⟩
  intro B hBK hB N ω z
  by_cases hz : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz
    subst z
    simp
  · have hp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have hf : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1)) =
        Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ‖z‖⁻¹) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have he : ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ ‖z‖⁻¹ ↔
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ * ‖z‖ ≤ 1 := by
        simpa only [one_div] using (le_div_iff₀ hp :
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1 / ‖z‖ ↔
          ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ * ‖z‖ ≤ 1)
      simpa only [mul_comm] using he.symm
    rw [hf]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum]
    have hb := hd B hBK hB N ω ‖z‖⁻¹ (inv_nonneg.mpr (norm_nonneg z))
    calc
      _ ≤ ‖z‖ ^ 4 * (D * (‖z‖⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg z) 4)
      _ = D * ‖z‖ ^ 2 := by field_simp

/-- Above unit source norm, the number of scaled multipliers of size at least
one grows at most quadratically in the source, uniformly over compact shapes. -/
theorem referenceLattice_compact_scaled_largeMultiplier_count
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (z : ℂ), 1 ≤ ‖z‖ →
      ((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)).card : ℝ) ≤
          C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_largeMultiplier_count χ K hK hdet
  refine ⟨2 * C, by positivity, ?_⟩
  intro B hBK hB N ω z hz
  have hp : 0 < ‖z‖ := by linarith
  have he : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)) =
      Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖⁻¹ ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h := (div_le_iff₀ hp : 1 / ‖z‖ ≤
      ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ↔
      1 ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ * ‖z‖)
    simpa only [one_div, mul_comm] using h.symm
  rw [he]
  have hb := hc B hBK hB N ω ‖z‖⁻¹ (inv_pos.mpr hp)
  rw [inv_inv] at hb
  have hs : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hs)]

/-- The small-multiplier paired product retains its signed quadratic trace;
its remaining exponential cost is uniform and quadratic in the source. -/
theorem referenceLattice_compact_smallMultiplier_product_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (z : ℂ),
      ‖∏ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        (1 - (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2)‖ ^ 2 ≤
      Real.exp ((∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        (-2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re)) +
          D * ‖z‖ ^ 2) := by
  obtain ⟨D, hD, hd⟩ :=
    referenceLattice_compact_scaled_smallMultiplier_fourth_bound χ K hK hdet
  refine ⟨D, hD, ?_⟩
  intro B hBK hB N ω z
  let s := Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
    ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1)
  have hp := referenceLattice_pairedProduct_norm_sq_le_exp s
    (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2)
  apply hp.trans
  apply Real.exp_le_exp.mpr
  simp only [Finset.sum_add_distrib, norm_pow]
  simp only [s, ← pow_mul, show 2 * 2 = 4 by norm_num]
  linarith [hd B hBK hB N ω z]

end TiltedIsing.Impl.RG
