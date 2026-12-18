-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSchur
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Cubic root bounds from operator and Hilbert–Schmidt estimates -/

@[expose] public section

open Matrix
open scoped BigOperators ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

/-- The squared Hilbert–Schmidt mass of a finite complex matrix. -/
noncomputable def referenceLatticeChiralHSSq {ι : Type*} [Fintype ι]
    (T : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖T i j‖ ^ 2

private theorem hsSq_eq_trace {ι : Type*} [Fintype ι] (T : Matrix ι ι ℂ) :
    (referenceLatticeChiralHSSq T : ℂ) = (T * Tᴴ).trace := by
  simp only [referenceLatticeChiralHSSq, Complex.ofReal_sum, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = T i j * conj (T i j)
  rw [Complex.mul_conj, Complex.sq_norm]

private theorem hsSq_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    referenceLatticeChiralHSSq (Uᴴ * T * U) = referenceLatticeChiralHSSq T := by
  apply Complex.ofReal_injective
  rw [hsSq_eq_trace, hsSq_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  calc
    _ = (Uᴴ * (T * Tᴴ * U)).trace := by
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU', Matrix.one_mul]
    _ = _ := by
      rw [Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc, hU', Matrix.mul_one]

private theorem entry_norm_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (i j : ι) : ‖T i j‖ ≤ ‖T‖ := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 j 1
  have hv : ‖v‖ = 1 := by simp [v]
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T
  have he : (L v) i = T i j := by
    change WithLp.ofLp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) T v) i = _
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, v, PiLp.single_apply]
  rw [← he, ← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖(L v) i‖ ≤ ‖L‖
  simpa only [hv, mul_one] using
    (PiLp.norm_apply_le (L v) i).trans (ContinuousLinearMap.le_opNorm L v)

private theorem diag_cube_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    (∑ i, ‖(Uᴴ * T * U) i i‖ ^ 3) ≤ ‖T‖ * referenceLatticeChiralHSSq T := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h₁ : U ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have h₂ : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using hU')
  let W := Uᴴ * T * U
  have hW : ‖W‖ = ‖T‖ := by
    dsimp [W]
    rw [CStarRing.norm_mul_mem_unitary _ h₁, CStarRing.norm_mem_unitary_mul _ h₂]
  calc
    _ ≤ ∑ i, ‖T‖ * ‖W i i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right ((entry_norm_le_opNorm W i i).trans_eq hW) (sq_nonneg _)
    _ = ‖T‖ * ∑ i, ‖W i i‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ ‖T‖ * referenceLatticeChiralHSSq W := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖W i j‖) (Finset.mem_univ i)
    _ = _ := by rw [hsSq_unitary_conj T U hU]

/-- Cubic characteristic-root mass is controlled by the cubed sum of the
cube roots of the per-piece operator times squared Hilbert–Schmidt bounds.
The matrices are all tested in the same unitary root basis of their sum. -/
theorem referenceLatticeChiral_root_cube_sum_le_of_decomposition
    {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (T : α → Matrix ι ι ℂ) (b : α → ℝ)
    (hT : ∀ j ∈ s, ‖T j‖ * referenceLatticeChiralHSSq (T j) ≤ b j) :
    (((∑ j ∈ s, T j).charpoly.roots.map fun z => ‖z‖ ^ 3).sum) ≤
      (∑ j ∈ s, b j ^ (1 / 3 : ℝ)) ^ 3 := by
  classical
  let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let R := ∑ j ∈ s, T j
  obtain ⟨U, hU, hroots⟩ := referenceLatticeChiral_exists_unitary_root_diagonal R
  let D : Matrix ι ι ℂ →ₗ[ℂ] PiLp 3 (fun _ : ι => ℂ) :=
    { toFun := fun X => WithLp.toLp 3 (fun i => (Uᴴ * X * U) i i)
      map_add' := by intro X Y; ext i; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intro c X; ext i; simp }
  have hnorm (X : Matrix ι ι ℂ) :
      ‖D X‖ = (∑ i, ‖(Uᴴ * X * U) i i‖ ^ 3) ^ (1 / 3 : ℝ) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    have h₃ : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
    simp only [h₃, Nat.cast_ofNat, D, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    simp_rw [← show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.rpow_natCast]
  have hpow (X : Matrix ι ι ℂ) : ‖D X‖ ^ 3 = ∑ i, ‖(Uᴴ * X * U) i i‖ ^ 3 := by
    rw [hnorm, ← Real.rpow_mul_natCast (Finset.sum_nonneg fun i _ => by positivity)]
    norm_num
  have hDb (j) (hj : j ∈ s) : ‖D (T j)‖ ≤ b j ^ (1 / 3 : ℝ) := by
    rw [hnorm]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity)
      ((diag_cube_le (T j) U hU).trans (hT j hj)) (by norm_num)
  change (R.charpoly.roots.map fun z => ‖z‖ ^ 3).sum ≤ _
  rw [hroots, Multiset.map_map]
  change (∑ i, ‖(Uᴴ * R * U) i i‖ ^ 3) ≤ _
  rw [← hpow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 3
  calc
    ‖D R‖ = ‖∑ j ∈ s, D (T j)‖ := by rw [show R = ∑ j ∈ s, T j from rfl, map_sum]
    _ ≤ ∑ j ∈ s, ‖D (T j)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hDb

end TiltedIsing.Impl.RG
