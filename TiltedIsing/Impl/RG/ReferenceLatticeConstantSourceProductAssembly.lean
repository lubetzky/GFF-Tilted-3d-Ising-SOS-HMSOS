-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceLargeProduct
import Mathlib.Tactic

/-! # Assembly of the compact-shape determinant product estimates -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A uniform estimate for the signed small-multiplier trace yields quadratic
exponential growth of the constant-source determinant on a compact shape family. -/
theorem referenceLatticeConstantSourceFactor_compact_bound_of_smallTrace
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (T : ℝ) (hT : 0 ≤ T)
    (htrace : ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        (-2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re)) ≤
          T * ‖z‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨D, hD, hd⟩ := referenceLattice_compact_smallMultiplier_product_bound χ K hK hdet
  obtain ⟨E, hE, he⟩ := referenceLattice_compact_scaled_largeMultiplier_first_sum χ K hK hdet
  refine ⟨T + D + 4 * E, by positivity, ?_⟩
  intro B hBK hB N ω z
  let f : ReferenceLatticeRetainedMode χ B hB N → ℂ := fun k =>
    1 - (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2
  let s := Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
    ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1)
  let t := Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
    ¬ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1)
  have hp : (∏ k, f k) = (∏ k ∈ s, f k) * ∏ k ∈ t, f k := by
    symm
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ _ _
  have hsub : t ⊆ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖) := by
    intro k hk
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_of_lt (lt_of_not_ge hk)
  have ht : ‖∏ k ∈ t, f k‖ ≤ Real.exp (2 * E * ‖z‖ ^ 2) := by
    have hsum : (∑ k ∈ t, ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖) ≤
        ∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
          1 ≤ ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖),
          ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    apply (referenceLattice_pairedProduct_norm_le_exp_sum_norm t _).trans
    apply Real.exp_le_exp.mpr
    have hb := he B hBK hB N ω z
    linarith
  have hs := hd B hBK hB N ω z
  have htr := htrace B hBK hB N ω z
  rw [← show 2 * 2 = 4 by norm_num, pow_mul, ← norm_pow,
    referenceLatticeConstantSourceFactor_sq]
  change ‖∏ k, f k‖ ^ 2 ≤ _
  rw [hp, norm_mul, mul_pow]
  calc
    _ ≤ Real.exp ((T + D) * ‖z‖ ^ 2) * Real.exp (2 * E * ‖z‖ ^ 2) ^ 2 := by
      gcongr
      exact hs.trans (Real.exp_le_exp.mpr (by nlinarith))
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1 <;> ring

end TiltedIsing.Impl.RG
