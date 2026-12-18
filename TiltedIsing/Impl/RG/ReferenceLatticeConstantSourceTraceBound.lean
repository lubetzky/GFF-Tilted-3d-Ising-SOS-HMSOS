-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceBound

/-! # Determinant bound retaining the quadratic trace -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A paired product estimate retains the signed quadratic term and bounds the
remainder by a fourth power. -/
theorem referenceLattice_pairedProduct_norm_sq_le_exp {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) :
    ‖∏ i ∈ s, (1 - a i)‖ ^ 2 ≤
      Real.exp (∑ i ∈ s, (-2 * (a i).re + ‖a i‖ ^ 2)) := by
  rw [norm_prod, ← Finset.prod_pow, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i hi
  have h : ‖(1 : ℂ) - a i‖ ^ 2 = 1 - 2 * (a i).re + ‖a i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [h]
  linarith [Real.add_one_le_exp (-2 * (a i).re + ‖a i‖ ^ 2)]

/-- The finite determinant estimate separates the signed quadratic trace from
an absolutely summable fourth-power remainder. -/
theorem referenceLatticeConstantSourceFactor_norm_four_le_exp_trace
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ) :
    ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
      Real.exp (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        (-2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re +
          ‖z * referenceLatticePropagatorMultiplier χ B hB N ω k‖ ^ 4)) := by
  have h := referenceLattice_pairedProduct_norm_sq_le_exp Finset.univ
    (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      (z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2)
  rw [← referenceLatticeConstantSourceFactor_sq, norm_pow] at h
  simpa [← pow_mul] using h

end TiltedIsing.Impl.RG
