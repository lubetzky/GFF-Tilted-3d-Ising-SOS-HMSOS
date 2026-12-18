-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighStep
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentHighStep
import Mathlib.Tactic

/-! # A depth-independent bound for the high-field prescribed recursion -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem highStep_budget_le {θ lam A Q η : ℝ} (hθ : θ < 1) (hQ : 0 ≤ Q) :
    let M := Q + (2 * lam * A ^ 2) / (1 - θ)
    θ * (M * η ^ 2) + 2 * lam * (A * η) ^ 2 ≤ M * η ^ 2 := by
  intro M
  have hM : (1 - θ) * M = (1 - θ) * Q + 2 * lam * A ^ 2 := by
    unfold M
    field_simp [ne_of_gt (sub_pos.mpr hθ)]
  have hp : 0 ≤ (1 - θ) * Q := mul_nonneg (sub_nonneg.mpr hθ.le) hQ
  have hz : θ * M + 2 * lam * A ^ 2 ≤ M := by linarith
  calc
    _ = (θ * M + 2 * lam * A ^ 2) * η ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)

/-- The high-field norm of the actual prescribed input has quadratic
size on every prefix whose ordinary mass is linear in the activities.
The bound uses the same constants at each depth, with a quadratic seed
and the common normalized shell controls. -/
theorem preparedParentPrescribed_higherDegree_normAt_le_of_preparedMass
    (D : KernelChart) (κ b c₁ cΓ A Q : ℝ)
    (hb : 0 < b) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hQ : 0 ≤ Q)
    (hθ : (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 < 1) :
    let θ := (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
    let M := Q + (2 * (c₁ / cΓ) * A ^ 2) / (1 - θ)
    ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ) (η : ℝ),
      0 ≤ A * η → (c₁ / cΓ) * (A * η) ≤ 1 →
      let H (j : ℕ) : Hist j := fun i => h i.val
      let s := infraredScale D.shell
      let P := fun j => D.prescribed V h j
      ((chartHigherDegree (D.input (H 0) V)).normAt κ b (s 0) ≤ ENNReal.ofReal (Q * η ^ 2)) →
      (∀ j ≤ J, (D.input (H j) (P j)).normAt κ b (s j) ≤ ENNReal.ofReal (A * η)) →
      (∀ j ≤ J, Nonempty (JetKernelTreeShellControl (D.pair (H j)) κ (s j) c₁ cΓ)) →
      (∀ j ≤ J, ‖(h (j + 1)).2‖ ≤ 1 / 96) →
      (∀ j ≤ J, (2 * ‖1 + (h (j + 1)).2‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt cΓ / b) ≤ 1) →
      ∀ j ≤ J + 1, (chartHigherDegree (D.input (H j) (P j))).normAt κ b (s j) ≤
        ENNReal.ofReal (M * η ^ 2) := by
  intro θ M V h J η hx hsmall H s P hseed hm hS hz hres j hj
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg hc₁.le hcΓ.le
  have hqM : Q ≤ M :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) (sq_nonneg _))
      (sub_nonneg.mpr hθ.le))
  have hM : 0 ≤ M := hQ.trans hqM
  have hcarry : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by positivity
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hself : 0 ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 := by positivity
  induction j with
  | zero =>
    exact hseed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hqM (sq_nonneg _)))
  | succ j ih =>
    have hj' : j ≤ J := by omega
    have hp := ih (by omega)
    obtain ⟨S⟩ := hS j hj'
    let ζ := 1 + (h (j + 1)).2
    have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz j hj'
    have hinput :
        chartHigherDegree (D.input (H (j + 1)) (P (j + 1))) =
          chartHigherDegree ((D.step (H j) (P j)).normalize ζ) := by
      have h₁ := preparedParentRestart_higherDegree D (H (j + 1)) (D.step (H j) (P j))
      have h₂ := chartHigherDegree_normalize (D.step (H j) (P j)) ζ
      exact h₁.trans h₂.symm
    have hs : s (j + 1) = s j / 2 := infraredScale_succ D.shell j
    have hStep := preparedParentStep_higherDegree_normAt_le_of_shellControl D (H j) (P j) S hb ζ
      hζ (hres j hj') hx (hm j hj') hsmall
    calc
      _ = (chartHigherDegree ((D.step (H j) (P j)).normalize ζ)).normAt κ b (s j / 2) :=
        congrArg₂ (fun K : JetKernel D.p => fun r : ℝ => K.normAt κ b r) hinput hs
      _ ≤ ENNReal.ofReal θ *
          (chartHigherDegree (D.input (H j) (P j))).normAt κ b (s j) +
          ENNReal.ofReal (2 * (c₁ / cΓ) * (A * η) ^ 2) := by
        simpa only [θ, ENNReal.ofReal_add hcarry hself] using hStep
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (M * η ^ 2) +
          ENNReal.ofReal (2 * (c₁ / cΓ) * (A * η) ^ 2) :=
        add_le_add (mul_le_mul_right hp _) le_rfl
      _ = ENNReal.ofReal (θ * (M * η ^ 2) + 2 * (c₁ / cΓ) * (A * η) ^ 2) := by
        have hθ₀ : 0 ≤ θ := add_nonneg hcarry hself
        have h₁ : 0 ≤ θ * (M * η ^ 2) := mul_nonneg hθ₀ (mul_nonneg hM (sq_nonneg _))
        have h₂ : 0 ≤ 2 * (c₁ / cΓ) * (A * η) ^ 2 := by positivity
        rw [ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_mul hθ₀]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (highStep_budget_le hθ hQ)

end TiltedIsing.Impl.Reference.GMT17NativeShell
