-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteChart
import Mathlib.Tactic

/-! # Chart norm of the physical kinetic correction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

/-- The two directions of the onsite kinetic correction have the same
engineering scale as the quadratic chart norm. In particular the norm
bound costs no inverse shell scale (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalLinearCorrectionChart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w x, ‖τ w x‖ = 1) (D : InfraredShellData)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (z : ℂ) :
    ‖lastMode_causalLinearCorrectionChart Γ τ D κ ρ s z‖ ≤
      ρ ^ 2 * ‖z‖ *
        (∑ w : Fin 2, ∑ a : Fin 2,
          ‖linearDispersion D w (if a = 0 then (1, 0) else (0, 1))‖) := by
  have horder (a : Fin 2) : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
  unfold lastMode_causalLinearCorrectionChart
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ w : Fin 2, ∑ a : Fin 2,
        ‖lastMode_onsiteJetChart Γ τ κ ρ s w (JetMultiIndex.unit a)
          (Complex.I * (-z * linearDispersion D w (if a = 0 then (1, 0) else (0, 1))))‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      simp only [lastMode_onsiteJetChart_norm Γ τ hτ κ ρ s hρ hs, horder,
        pow_one, div_mul_cancel₀ _ hs.ne', norm_mul, Complex.norm_I, norm_neg, one_mul,
        Finset.mul_sum, ← mul_assoc]

/-- The kinetic subtraction of the actual matched history contributes a
quadratic smallness budget, uniform in shell scale and unit twist, from
the input's common bounds on the local differential and ratio
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalCorrection_norm_le_of_ratio
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ v x, ‖τ v x‖ = 1) (κ ρ : ℝ) (hρ : 0 < ρ)
    (B C : ℝ) (hB : 0 ≤ B)
    (hlin : ∀ v, ‖M.infrared.shell.differential v‖ ≤ B) (j : ℕ)
    (hratio : |M.bulk.referenceNormalization (j + 1) /
      M.bulk.referenceNormalization j - 1| ≤ C * δ ^ 2) :
    ‖lastMode_causalLinearCorrectionChart Γ τ M.infrared.shell κ ρ
      (infraredScale M.infrared.shell (j + 1)) (M.torusHistory.z (j + 1))‖ ≤
      (4 * ρ ^ 2 * B * C) * δ ^ 2 := by
  let s := infraredScale M.infrared.shell (j + 1)
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hz : ‖M.torusHistory.z (j + 1)‖ ≤ C * δ ^ 2 := by
    change ‖(M.bulk.referenceNormalization (j + 1) : ℂ) /
      (M.bulk.referenceNormalization j : ℂ) - 1‖ ≤ _
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hratio
  have hsum : (∑ v : Fin 2, ∑ a : Fin 2,
      ‖linearDispersion M.infrared.shell v (if a = 0 then (1, 0) else (0, 1))‖) ≤ 4 * B := by
    calc
      _ ≤ ∑ _v : Fin 2, ∑ _a : Fin 2, B := by
        refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ => ?_
        let q : ℝ × ℝ := if a = 0 then (1, 0) else (0, 1)
        have hq : ‖q‖ = 1 := by dsimp only [q]; split_ifs <;> norm_num [Prod.norm_def]
        change ‖M.infrared.shell.differential v q‖ ≤ B
        exact ((M.infrared.shell.differential v).le_opNorm q).trans (by rw [hq, mul_one]; exact hlin v)
      _ = _ := by simp; ring
  refine (lastMode_causalLinearCorrectionChart_norm_le Γ τ hτ _ κ ρ s hρ hs _).trans ?_
  calc
    _ ≤ (ρ ^ 2 * ‖M.torusHistory.z (j + 1)‖) * (4 * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (ρ ^ 2 * (C * δ ^ 2)) * (4 * B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
