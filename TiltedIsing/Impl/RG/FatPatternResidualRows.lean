-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternResidualGramDeterminant
import Mathlib.Tactic

/-! # Actual residual row forms

See the proof of Proposition 5.5 [`prop:fat_pattern`]. A residual row is an unchanged Green row, or a
Kasteleyn row restricted to any subset of its three lattice neighbors.
The coordinate convention is fixed by the source symbol
`μ(k)=a+b exp(ik₁)+c exp(ik₂)` at §5.1 [`sec:fat-determinant`].
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Neighbor coordinates in the symbol convention of §5.1 [`sec:fat-determinant`]. -/
@[expose] def fatPatternSymbolNeighbor (x : ℤ × ℤ) (r : Fin 3) : ℤ × ℤ :=
  ![x, x + (1, 0), x + (0, 1)] r

/-- The corresponding coefficients of the source Kasteleyn operator. -/
@[expose] def fatPatternSymbolWeight (w : LiquidHoneycombWeights) (r : Fin 3) : ℝ :=
  ![w.a, w.b, w.c] r

/-- The two kinds of residual rows in the proof of Proposition 5.5 [`prop:fat_pattern`]. The restricted row
retains exactly the indicated directional entries of a patch matrix. -/
inductive FatPatternResidualRow where
  | ordinary (x : ℤ × ℤ)
  | restricted (x : ℤ × ℤ) (directions : Finset (Fin 3))

/-- A residual row applied to a column of the actual free Green kernel. -/
@[expose] noncomputable def fatPatternResidualEntry (w : LiquidHoneycombWeights)
    (row : FatPatternResidualRow) (y : ℤ × ℤ) : ℂ :=
  match row with
  | .ordinary x => freeGreenKernel w (x - y)
  | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) *
      freeGreenKernel w (fatPatternSymbolNeighbor x r - y)

theorem fatPatternSymbolWeight_bounds (w : LiquidHoneycombWeights) (r : Fin 3) :
    0 ≤ fatPatternSymbolWeight w r ∧ fatPatternSymbolWeight w r ≤ 1 := by
  have ha : w.a ≤ 1 := by rw [← w.max_eq_one]; exact le_max_left _ _
  have hb : w.b ≤ 1 := by rw [← w.max_eq_one]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc : w.c ≤ 1 := by rw [← w.max_eq_one]; exact (le_max_right _ _).trans (le_max_right _ _)
  fin_cases r <;> simp [fatPatternSymbolWeight, w.a_pos.le, w.b_pos.le, w.c_pos.le, ha, hb, hc]

/-- A patch row changes only the first Gram vector. -/
theorem fatPatternResidualRows_gram (w : LiquidHoneycombWeights) :
    ∃ A : FatPatternResidualRow → Lp ℂ 2 fatPatternMomentumMeasure,
      ∃ B : (ℤ × ℤ) → Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ row y, fatPatternResidualEntry w row y = ⟪A row, B y⟫_ℂ) ∧
      (∀ row, ‖A row‖ ≤ 3 * Real.sqrt (fatPatternGramConstant w)) ∧
      (∀ y, ‖B y‖ ≤ Real.sqrt (fatPatternGramConstant w)) := by
  obtain ⟨a, b, hinner, ha, hb⟩ := fatPatternFreeGreen_gram w
  let A : FatPatternResidualRow → Lp ℂ 2 fatPatternMomentumMeasure := fun row =>
    match row with
    | .ordinary x => a x
    | .restricted x s => ∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • a (fatPatternSymbolNeighbor x r)
  have hna (x) : ‖a x‖ = Real.sqrt (fatPatternGramConstant w) := by
    rw [← ha x, Real.sqrt_sq (norm_nonneg _)]
  have hnb (x) : ‖b x‖ = Real.sqrt (fatPatternGramConstant w) := by
    rw [← hb x, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨A, b, ?_, ?_, fun y => (hnb y).le⟩
  · intro row y
    cases row with
    | ordinary x => exact hinner x y
    | restricted x s =>
      simp only [A, fatPatternResidualEntry, sum_inner, inner_smul_left,
        Complex.conj_ofReal, hinner]
  · intro row
    cases row with
    | ordinary x =>
      change ‖a x‖ ≤ _
      rw [hna]
      nlinarith [Real.sqrt_nonneg (fatPatternGramConstant w)]
    | restricted x s =>
      change ‖∑ r ∈ s, (fatPatternSymbolWeight w r : ℂ) • a (fatPatternSymbolNeighbor x r)‖ ≤ _
      calc
        _ ≤ ∑ r ∈ s, ‖(fatPatternSymbolWeight w r : ℂ) • a (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ s, Real.sqrt (fatPatternGramConstant w) := by
          apply Finset.sum_le_sum
          intro r _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (fatPatternSymbolWeight_bounds w r).1, hna]
          exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (fatPatternSymbolWeight_bounds w r).2
        _ ≤ 3 * Real.sqrt (fatPatternGramConstant w) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hs : s.card ≤ 3 := by simpa using s.card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (Real.sqrt_nonneg _)

/-- The residual minor has a bound exponential in its size, with no
factorial. This is the analytic estimate used after identity-row deletion. -/
theorem fatPatternResidualDeterminant_le (w : LiquidHoneycombWeights) {r : ℕ}
    (rows : Fin r → FatPatternResidualRow) (columns : Fin r → ℤ × ℤ) :
    ‖(Matrix.of fun i j => fatPatternResidualEntry w (rows i) (columns j)).det‖ ≤
      max 1 (3 * fatPatternGramConstant w) ^ r := by
  obtain ⟨A, B, hinner, hA, hB⟩ := fatPatternResidualRows_gram w
  simp_rw [hinner]
  calc
    _ ≤ (∏ i, ‖A (rows i)‖) * ∏ j, ‖B (columns j)‖ := fatPatternGramHadamard _ _
    _ ≤ (∏ _i : Fin r, 3 * Real.sqrt (fatPatternGramConstant w)) *
        ∏ _j : Fin r, Real.sqrt (fatPatternGramConstant w) := by
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _)
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hB _)
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      · positivity
    _ = (3 * fatPatternGramConstant w) ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
      congr 1
      rw [mul_assoc, Real.mul_self_sqrt (fatPatternGramConstant_nonneg w)]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (fatPatternGramConstant_nonneg w)) (le_max_right _ _) _

/-- The exact exponent in the proof of Proposition 5.5 [`prop:fat_pattern`], once the identity-row reduction
has established the actual residual size. This helper does not assume or
replace that geometric/combinatorial reduction. -/
theorem fatPatternResidualDeterminant_le_fraction (w : LiquidHoneycombWeights)
    {r n : ℕ} (rows : Fin r → FatPatternResidualRow) (columns : Fin r → ℤ × ℤ)
    (η : ℝ) (hsize : (r : ℝ) ≤ η * n) :
    ‖(Matrix.of fun i j => fatPatternResidualEntry w (rows i) (columns j)).det‖ ≤
      (max 1 (3 * fatPatternGramConstant w)) ^ (η * n) := by
  calc
    _ ≤ max 1 (3 * fatPatternGramConstant w) ^ r := fatPatternResidualDeterminant_le w rows columns
    _ = max 1 (3 * fatPatternGramConstant w) ^ (r : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hsize

end TiltedIsing.Impl.RG
