-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentProjectionMemory
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Receiving-scale bounds for the carry mark -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17Native
open scoped ENNReal

private theorem carry_radius_pos (l : ℕ) : 0 < radius l := by
  unfold radius
  positivity

private theorem carry_samplingRadius_le (D : InfraredShellData) (l : ℕ) (hl : 1 ≤ l) :
    chartCellSamplingRadius D l ≤ (Real.pi / 2 + Real.sqrt 2 * (2 * Real.pi / 3)) * radius l := by
  unfold chartCellSamplingRadius
  apply max_le
  · have hD : 2 * D.dStar.val ≤ Real.pi / 2 := by linarith [D.chart_radius]
    rw [show 2 * infraredScale D l = (2 * D.dStar.val) * radius l by
      unfold infraredScale radius
      ring]
    exact mul_le_mul_of_nonneg_right
      (hD.trans (le_add_of_nonneg_right (by positivity))) (carry_radius_pos l).le
  · rw [max_eq_left hl, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (carry_radius_pos l).le

/-- At the receiver the same fractional-site representation pays its
localization power at the receiver's radius. The ratio records the gain
relative to making the mark at the producing shell. -/
theorem preparedParentCarryKernel_receiving_bound :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (D : InfraredShellData) (k l : ℕ), 1 ≤ k → k ≤ l →
      ∀ (b : ℝ) (w : ℂ),
      (preparedParentCarryKernel (chartCellSamplingRadius D l) w).normAt
          κ b (infraredScale D l) ≤
        ENNReal.ofReal (C * b ^ 4 * ‖w‖ * (radius k * (radius l / radius k))) := by
  obtain ⟨C, κ, hC, hκ, hn⟩ := preparedParentCarryKernel_normAt_le
  let A := Real.pi / 2 + Real.sqrt 2 * (2 * Real.pi / 3)
  refine ⟨C * A, κ, by dsimp [A]; positivity, hκ, ?_⟩
  intro D k l hk hkl b w
  have hs : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  have hsd : infraredScale D l ≤ chartCellSamplingRadius D l :=
    (show infraredScale D l ≤ 2 * infraredScale D l by linarith).trans (le_max_left _ _)
  have hd := chartCellSamplingRadius_pos D l
  have hπ := (chartCellSamplingRadius_lt D l).le
  refine (hn _ hd hπ _ b hs.le hsd w).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show radius k * (radius l / radius k) = radius l by
    field_simp [(carry_radius_pos k).ne']]
  calc
    _ ≤ C * b ^ 4 * ‖w‖ * (A * radius l) :=
      mul_le_mul_of_nonneg_left (carry_samplingRadius_le D l (hk.trans hkl)) (by positivity)
    _ = _ := by ring

/-- Sum the first-order carry gain over all receivers of one producing
shell. The constant consumes the difference between the exponents
one and three quarters. -/
theorem preparedParentCarry_receivingMemory_le (j k : ℕ) :
    (∑ l ∈ Finset.range (j - k + 1),
      Packet3.memory (3 / 4) j (k + l) * (radius k * (radius (k + l) / radius k))) ≤
      (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ *
        (Packet3.memory (3 / 4) j k * radius k) := by
  have h := preparedParentProjection_receivingMemory_le j k
  have hr := carry_radius_pos k
  have hterm (l : ℕ) :
      Packet3.memory (3 / 4) j (k + l) * (radius k ^ 2 * (radius (k + l) / radius k)) =
        radius k * (Packet3.memory (3 / 4) j (k + l) *
          (radius k * (radius (k + l) / radius k))) := by ring
  simp_rw [hterm] at h
  rw [← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  exact h.trans_eq (by ring)

/-- The total carry budget has the same three-quarter short memory rate
as the three original mark families. -/
theorem preparedParentCarryMemory_le (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), if k = 0 then 0 else Packet3.memory (3 / 4) j k * radius k) ≤
      (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ * Packet3.memory (3 / 4) j 0 := by
  have h := preparedParentCarry_receivingMemory_le j 0
  have hr : radius 0 = 1 := by norm_num [radius]
  simp only [Nat.sub_zero, Nat.zero_add, hr, div_one, one_mul, mul_one] at h
  refine (Finset.sum_le_sum (g := fun k => Packet3.memory (3 / 4) j k * radius k)
    (fun k _ => ?_)).trans h
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (carry_radius_pos 0).le
  · simp [hk]

/-- On active modes the correction to the actual singleton chart
address is exactly the weighted sampled kernel at the receiver. -/
theorem preparedParentCarryKernel_matchesRoot (D : InfraredShellData) (j l : ℕ)
    (hl : 1 ≤ l) (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ) :
    let w := 2 * (h (j + 1)).1.2.2
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    ∃ i : out.Ix, ∀ q : Fin 4 → GMT17Printed.Momentum,
      (∑ α, chartSignedPhysicalMomentum q α = 0) →
      cutoffLift l (-chartCellMomentum (q 1)) ≠ 0 →
      cutoffLift l (-chartCellMomentum (q 3)) ≠ 0 →
      GMT17Printed.preparedParentPrintedCarryStart w 0 q +
          GMT17Printed.preparedParentPrintedCarryStart w e₁ q - (out.term i).symbol 3 id q =
        (preparedParentCarryKernel (chartCellSamplingRadius D l) w).symbol 3 id q := by
  intro w out
  obtain ⟨i, hi⟩ := GMT17Printed.preparedParentCanonicalCarry_sub_eq D j V h
  refine ⟨i, fun q hc h₁ h₃ => ?_⟩
  exact (hi q hc).trans (preparedParentCarryKernel_symbol_onActive D l hl w q h₁ h₃).symm

end TiltedIsing.Impl.Reference.GMT17NativeShell
