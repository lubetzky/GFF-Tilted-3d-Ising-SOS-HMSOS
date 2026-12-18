-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSupportWeight
import Mathlib.Tactic

/-! # Support errors in the alternating moving ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A diameter-weighted error on spatial support coefficients bounds
the alternating row error at the representative radius. The degree
weight cancels the inverse radius of every retained field, including
the two flavour choices per occurrence (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletAlternatingChartError_le_supportMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c₁ c₂ err : Finset (Fin (2 * d)) → ℂ)
    (r κ ρ s a : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hs : 0 < s)
    (hscale : 2 * ρ * Real.sqrt s ≤ r) (ha : κ * Real.sqrt s ≤ a)
    (hcoeff : ∀ U, 2 ≤ U.card →
      ‖c₁ U - c₂ U‖ ≤ |r|⁻¹ ^ U.card * ‖err U‖) :
    let rows c := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c))
    finiteVolumeJetRowNorm Γ (fun n α z =>
      finiteVolumeBBFAlternatingRow Γ τ (rows c₁ n) α z -
      finiteVolumeBBFAlternatingRow Γ τ (rows c₂ n) α z) κ ρ s ≤
    ENNReal.ofReal ((Fintype.card Q[Γ] : ℝ)⁻¹) * ENNReal.ofReal ((s ^ 2)⁻¹) *
      ∑ U, if 2 ≤ U.card then
        ENNReal.ofReal (Real.exp (a * Real.sqrt (lastModeOutputDiameter Γ x U)) * ‖err U‖)
      else 0 := by
  intro rows
  let c U := c₁ U - c₂ U
  have hrow (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → Q[Γ]) :
      rows c n α z = rows c₁ n α z - rows c₂ n α z := by
    have hgroup (y : Fin (n + 2) → Q[Γ]) :
        lastMode_ultravioletGroupedSiteRows b x c n α y =
          lastMode_ultravioletGroupedSiteRows b x c₁ n α y -
          lastMode_ultravioletGroupedSiteRows b x c₂ n α y := by
      unfold lastMode_ultravioletGroupedSiteRows
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro U _
      split_ifs
      · rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w _
        split_ifs <;> simp [c]
      · simp
    simp only [rows, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hgroup,
      Finset.sum_sub_distrib, mul_sub, sub_div]
  have halt :
      (fun n α z => finiteVolumeBBFAlternatingRow Γ τ (rows c₁ n) α z -
        finiteVolumeBBFAlternatingRow Γ τ (rows c₂ n) α z) =
        fun n => finiteVolumeBBFAlternatingRow Γ τ (rows c n) := by
    funext n α z
    simp only [finiteVolumeBBFAlternatingRow, hrow, mul_sub, Finset.sum_sub_distrib]
  rw [halt]
  refine (witnessGridAlternatingRows_norm_le Γ τ hτ κ ρ s hρ hs (rows c)).trans ?_
  refine (lastMode_ultravioletChartMass_le Γ τ hτ b x c κ ρ s hρ hs).trans ?_
  have hq : 0 ≤ (Fintype.card Q[Γ] : ℝ)⁻¹ := by positivity
  rw [lastMode_ultravioletEngineeringMass_eq Γ x (fun U => ‖c U‖)
    (fun _ => norm_nonneg _) _ κ ρ s hq hρ hs]
  simp only [← ENNReal.ofReal_zero, ← apply_ite ENNReal.ofReal]
  rw [mul_assoc, ← ENNReal.ofReal_sum_of_nonneg (f := fun U =>
    if 2 ≤ U.card then Real.exp (a * Real.sqrt (lastModeOutputDiameter Γ x U)) * ‖err U‖ else 0)
    (by intro U _; split_ifs <;> positivity)]
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro U _
    split_ifs with hU
    · rw [Real.sqrt_mul hs.le, ← mul_assoc κ]
      let e₁ := Real.exp ((κ * Real.sqrt s) * Real.sqrt (lastModeOutputDiameter Γ x U))
      let e₂ := Real.exp (a * Real.sqrt (lastModeOutputDiameter Γ x U))
      have he : e₁ ≤ e₂ :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))
      change (2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) * e₁ * ‖c U‖ ≤
        (s ^ 2)⁻¹ * (e₂ * ‖err U‖)
      calc
        _ ≤ (2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) * e₁ *
            (|r|⁻¹ ^ U.card * ‖err U‖) :=
          mul_le_mul_of_nonneg_left (hcoeff U hU) (by dsimp [e₁]; positivity)
        _ = ((2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) * |r|⁻¹ ^ U.card) *
            (e₁ * ‖err U‖) := by ring
        _ ≤ _ := mul_le_mul (lastMode_ultravioletDegreeWeight_le s ρ r hs hρ.le hr hscale _)
          (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by dsimp [e₁]; positivity) (by positivity)
    · simp

end TiltedIsing.Impl.Transfer
