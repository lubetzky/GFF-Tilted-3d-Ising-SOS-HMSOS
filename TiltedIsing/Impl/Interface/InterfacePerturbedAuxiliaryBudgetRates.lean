-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The rate arithmetic of the successive three-stage bound

With the third-stage rate `C₃ e^{-t/64}` at the temperature `t`, the inner rate `C₁ e^{-u/64}` at
`u = t - ε₃`, and the outer rate `C₁ e^{-v/64}` at `v = u - ε₁`, the three rates add up to at most
`M (1 + e^{1/64} + e^{2/64}) e^{-t/64}`, `M = max(C₃, C₁)`, as soon as `t ≥ 64 log M + 2`
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "both shifted temperatures are at least `t-1` for large `t`"). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

theorem auxiliaryBudget_rates (C₃ C₁ t u ε₁ v : ℝ) (hC₃ : 0 < C₃) (hC₁ : 0 < C₁)
    (ht : 64 * Real.log (max C₃ C₁) + 2 ≤ t) (hu : u = t - C₃ * Real.exp (-t / 64))
    (hε₁ : ε₁ = C₁ * Real.exp (-u / 64)) (hv : v = u - ε₁) :
    (t - 1 ≤ u ∧ t - 2 ≤ v) ∧
      C₃ * Real.exp (-t / 64) + ε₁ + C₁ * Real.exp (-v / 64) ≤
        max C₃ C₁ * (1 + Real.exp (1 / 64) + Real.exp (2 / 64)) * Real.exp (-t / 64) := by
  set M := max C₃ C₁ with hMdef
  have hM : 0 < M := lt_of_lt_of_le hC₃ (le_max_left _ _)
  have h3M : C₃ ≤ M := le_max_left _ _
  have h1M : C₁ ≤ M := le_max_right _ _
  have h0 : M * Real.exp (-t / 64) ≤ Real.exp (-2 / 64) := by
    calc M * Real.exp (-t / 64)
        ≤ M * Real.exp (-Real.log M - 2 / 64) := by
          apply mul_le_mul_of_nonneg_left _ hM.le
          apply Real.exp_le_exp.mpr
          linarith
      _ = Real.exp (-2 / 64) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hM]
          field_simp
  have he2 : Real.exp (-2 / 64) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hε3 : C₃ * Real.exp (-t / 64) ≤ 1 := by
    calc C₃ * Real.exp (-t / 64) ≤ M * Real.exp (-t / 64) :=
          mul_le_mul_of_nonneg_right h3M (Real.exp_nonneg _)
      _ ≤ 1 := h0.trans he2
  have hu1 : t - 1 ≤ u := by rw [hu]; linarith
  have hexpu : Real.exp (-u / 64) ≤ Real.exp (1 / 64) * Real.exp (-t / 64) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hε1le : ε₁ ≤ M * (Real.exp (1 / 64) * Real.exp (-t / 64)) := by
    rw [hε₁]
    calc C₁ * Real.exp (-u / 64) ≤ M * Real.exp (-u / 64) :=
          mul_le_mul_of_nonneg_right h1M (Real.exp_nonneg _)
      _ ≤ M * (Real.exp (1 / 64) * Real.exp (-t / 64)) :=
          mul_le_mul_of_nonneg_left hexpu hM.le
  have hε1 : ε₁ ≤ 1 := by
    refine hε1le.trans ?_
    have he1 : Real.exp (1 / 64) * Real.exp (-2 / 64) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; norm_num
    calc M * (Real.exp (1 / 64) * Real.exp (-t / 64))
        = Real.exp (1 / 64) * (M * Real.exp (-t / 64)) := by ring
      _ ≤ Real.exp (1 / 64) * Real.exp (-2 / 64) :=
          mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)
      _ ≤ 1 := he1
  have hv1 : t - 2 ≤ v := by rw [hv]; linarith
  have hexpv : Real.exp (-v / 64) ≤ Real.exp (2 / 64) * Real.exp (-t / 64) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine ⟨⟨hu1, hv1⟩, ?_⟩
  have hε2 : C₁ * Real.exp (-v / 64) ≤ M * (Real.exp (2 / 64) * Real.exp (-t / 64)) :=
    calc C₁ * Real.exp (-v / 64) ≤ M * Real.exp (-v / 64) :=
          mul_le_mul_of_nonneg_right h1M (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hexpv hM.le
  have hε3' : C₃ * Real.exp (-t / 64) ≤ M * Real.exp (-t / 64) :=
    mul_le_mul_of_nonneg_right h3M (Real.exp_nonneg _)
  calc C₃ * Real.exp (-t / 64) + ε₁ + C₁ * Real.exp (-v / 64)
      ≤ M * Real.exp (-t / 64) + M * (Real.exp (1 / 64) * Real.exp (-t / 64)) +
          M * (Real.exp (2 / 64) * Real.exp (-t / 64)) := by linarith
    _ = _ := by ring

end TiltedIsing.Impl.Interface
end
