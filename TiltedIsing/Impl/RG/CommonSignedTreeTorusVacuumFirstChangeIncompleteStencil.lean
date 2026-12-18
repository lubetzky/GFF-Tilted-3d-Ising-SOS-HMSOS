-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilBudget
import Mathlib.Tactic

/-! # Gram factors for incomplete rows of the left patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped ComplexConjugate InnerProductSpace

/-- Keep the delta only on complete rows. On the other rows move the
column scaling to the row factor of the original covariance. The column
cost can then be as small as the complete-row budget, while the large
row cost is incurred only in the declared set of incomplete rows. -/
theorem vacuumFirstChange_leftStencil_gram_with_incomplete
    {I H K : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A C D : Matrix I I ℂ) (bad : Finset I)
    (U W : I → H) (V Z : I → K) {η M B : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M)
    (hA : ∀ i, (∑ k, ‖A i k‖) ≤ B)
    (hC : ∀ i j, C i j = ⟪V i,Z j⟫_ℂ)
    (hV : ∀ i, ‖V i‖ ≤ M) (hZ : ∀ j, ‖Z j‖ ≤ M)
    (hU : ∀ i, ‖U i‖ ≤ η) (hW : ∀ j, ‖W j‖ ≤ η / 2)
    (hgood : ∀ i ∉ bad, ∀ j, (A*C) i j = D i j + ⟪U i,W j⟫_ℂ) :
    ∃ L R : I → WithLp 2 (H × K),
      (∀ i j, (A*C) i j = (if i ∈ bad then 0 else D i j) + ⟪L i,R j⟫_ℂ) ∧
      (∀ i ∉ bad, ‖L i‖ ≤ η) ∧
      (∀ i ∈ bad, ‖L i‖ ≤ (2 * (1+M) / η) * (B*M)) ∧
      ∀ j, ‖R j‖ ≤ η := by
  classical
  let c := η / (2 * (1+M))
  have hc : 0 < c := div_pos hη (by positivity)
  have hc' : c⁻¹ = 2 * (1+M) / η := by simp [c,inv_div]
  let F (i : I) := ∑ k, conj (A i k) • V k
  have hF (i : I) : ‖F i‖ ≤ B * M := calc
    _ ≤ ∑ k, ‖conj (A i k) • V k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖A i k‖ * M := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hV k) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) hM
  have hinner (i j : I) : (A*C) i j = ⟪F i,Z j⟫_ℂ := by
    simp [Matrix.mul_apply,hC,F,mul_comm]
  let L (i : I) : WithLp 2 (H × K) :=
    if i ∈ bad then WithLp.toLp 2 (0,(c⁻¹ : ℂ) • F i) else WithLp.toLp 2 (U i,0)
  let R (j : I) : WithLp 2 (H × K) := WithLp.toLp 2 (W j,(c : ℂ) • Z j)
  refine ⟨L,R,?_,?_,?_,?_⟩
  · intro i j
    by_cases hi : i ∈ bad
    · rw [hinner]
      simp only [hi,L,R,ite_true,zero_add,WithLp.prod_inner_apply,inner_zero_left,inner_smul_left]
      rw [map_inv₀, Complex.conj_ofReal, inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]
    · simpa [hi,L,R,WithLp.prod_inner_apply] using hgood i hi j
  · intro i hi
    simpa [L,hi,WithLp.prod_norm_eq_of_L2] using hU i
  · intro i hi
    have hL : ‖L i‖ = c⁻¹ * ‖F i‖ := by
      simp [L,hi,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    rw [hL,hc']
    exact mul_le_mul_of_nonneg_left (hF i) (by positivity)
  · intro j
    have hcZ : ‖(c : ℂ) • Z j‖ ≤ η / 2 := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      refine (mul_le_mul_of_nonneg_left (hZ j) hc.le).trans ?_
      have hd : 0 < 2 * (1+M) := by positivity
      dsimp [c]
      rw [div_mul_eq_mul_div,div_le_iff₀ hd]
      nlinarith [hη.le]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hη.le
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖W j‖ ^ 2 + ‖(c : ℂ) • Z j‖ ^ 2 ≤ η ^ 2
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hW j) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hcZ 2
    nlinarith [sq_nonneg η]

end TiltedIsing.Impl.RG.Packet3

