-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSchur
import Mathlib.Tactic

/-! # Recovering the absolute root sum from trace duality -/

public section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- In a unitary root basis, the conjugate phases of the diagonal define
a test contraction whose trace pairing is the absolute root sum. -/
theorem referenceLatticeChiral_exists_trace_eq_root_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    ∃ X : Matrix ι ι ℂ, ‖X‖ ≤ 1 ∧
      (X * T).trace = (((Matrix.charpoly T).roots.map fun z => ‖z‖).sum : ℝ) := by
  classical
  obtain ⟨U, hU, hRoots⟩ := referenceLatticeChiral_exists_unitary_root_diagonal T
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUmem : U ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr (by simpa [Matrix.star_eq_conjTranspose] using hU')
  let z := fun i => (Uᴴ * T * U) i i
  let d := fun i => conj (z i) / (‖z i‖ : ℂ)
  let P := Matrix.diagonal d
  let X := U * P * Uᴴ
  have hd (i : ι) : ‖d i‖ ≤ 1 := by
    by_cases hi : z i = 0
    · simp [d, hi]
    · have hpos := norm_pos_iff.mpr hi
      simp [d, Complex.norm_real, hpos.ne']
  have hnorm : ‖X‖ ≤ 1 := by
    change ‖U * P * Uᴴ‖ ≤ 1
    rw [CStarRing.norm_mul_mem_unitary _ hUstar, CStarRing.norm_mem_unitary_mul _ hUmem,
      Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hd
  have hprod (i : ι) : d i * z i = (‖z i‖ : ℂ) := by
    by_cases hi : z i = 0
    · simp [d, hi]
    · dsimp [d]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      rw [pow_two,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi))]
  refine ⟨X, hnorm, ?_⟩
  have he : (X * T).trace = (P * (Uᴴ * T * U)).trace := by
    change (U * P * Uᴴ * T).trace = _
    rw [Matrix.mul_assoc U P, Matrix.mul_assoc U,
      Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace]
  simp only [Matrix.diag_apply, P, Matrix.diagonal_mul]
  change (∑ i, d i * z i) = _
  simp_rw [hprod]
  rw [hRoots, Multiset.map_map]
  change (∑ i, (‖z i‖ : ℂ)) = ((∑ i, ‖z i‖ : ℝ) : ℂ)
  rw [Complex.ofReal_sum]

/-- A bound in trace duality controls the absolute eigenvalue sum. -/
theorem referenceLatticeChiral_root_mass_le_of_trace_dual
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ X : Matrix ι ι ℂ, ‖(X * T).trace‖ ≤ ‖X‖ * C) :
    ((Matrix.charpoly T).roots.map fun z => ‖z‖).sum ≤ C := by
  obtain ⟨X, hX, he⟩ := referenceLatticeChiral_exists_trace_eq_root_mass T
  have hpos : 0 ≤ ((Matrix.charpoly T).roots.map fun z => ‖z‖).sum := by
    apply Multiset.sum_nonneg
    simp only [Multiset.mem_map]
    rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg z
  have hb := (h X).trans (mul_le_of_le_one_left hC hX)
  rwa [he, Complex.norm_of_nonneg hpos] at hb

end TiltedIsing.Impl.RG
