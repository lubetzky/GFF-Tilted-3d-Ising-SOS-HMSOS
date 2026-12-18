-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedSum
public import TiltedIsing.Impl.RG.MarkedPartialUniformEntropy

/-! # Elementary estimates for the tails of the rooted `fat` and `thin` sums

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The geometric tail `u^B/(1 - u)` of the `fat` rooted sum
for `u ≤ exp(-2/√B)` is at most `2 √B exp(-2 √B) → 0`, and the history budget `B_β = ⌈√β⌉` tends to
infinity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Sos TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
noncomputable section

/-- The history budget tends to infinity. -/
theorem historyBudget_tendsto_atTop : Tendsto historyBudget atTop atTop := by
  rw [funext markedHistoryBudget_eq]
  unfold witnessBudget
  exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)

/-- The geometric tail of the `fat` rooted sum: for `B ≥ 1` and `0 ≤ u ≤ exp(-2/√B)`,
`u^B/(1 - u) ≤ 2 √B exp(-2 √B)`. -/
theorem fatTail_le {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 ≤ u) (huw : u ≤ Real.exp (-(2 / Real.sqrt B))) :
    u ^ B / (1 - u) ≤ 2 * Real.sqrt B * Real.exp (-(2 * Real.sqrt B)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hs : 1 ≤ Real.sqrt B := by rw [Real.one_le_sqrt]; exact hB1
  have hs0 : 0 < Real.sqrt B := by linarith
  set δ := 2 / Real.sqrt B with hδ
  have hδ0 : 0 < δ := by positivity
  set w := Real.exp (-δ) with hw
  have hw1 : w < 1 := by rw [hw, Real.exp_lt_one_iff]; linarith
  have hw0 : 0 < w := Real.exp_pos _
  -- 1/(1-w) ≤ 2√B
  have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hww : w * (1 + δ) ≤ 1 := by
    rw [hw, Real.exp_neg]
    calc (Real.exp δ)⁻¹ * (1 + δ) ≤ (Real.exp δ)⁻¹ * Real.exp δ :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  have hden : 1 / (1 - w) ≤ 2 * Real.sqrt B := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : δ * Real.sqrt B = 2 := by rw [hδ]; exact div_mul_cancel₀ _ hs0.ne'
    nlinarith [mul_pos hw0 hδ0, mul_pos hs0 hδ0]
  have hpow : u ^ B ≤ Real.exp (-(2 * Real.sqrt B)) := by
    calc u ^ B ≤ w ^ B := pow_le_pow_left₀ hu huw B
      _ = Real.exp (-(2 * Real.sqrt B)) := by
        rw [hw, ← Real.exp_nat_mul]
        congr 1
        rw [hδ]
        have key : (B : ℝ) / Real.sqrt B = Real.sqrt B := Real.div_sqrt
        rw [show (B : ℝ) * -(2 / Real.sqrt B) = -(2 * ((B : ℝ) / Real.sqrt B)) by ring, key]
  have h1u : 1 - w ≤ 1 - u := by linarith
  have hpos : 0 < 1 - w := by linarith
  calc u ^ B / (1 - u) ≤ Real.exp (-(2 * Real.sqrt B)) / (1 - w) :=
        div_le_div₀ (Real.exp_nonneg _) hpow hpos h1u
    _ = Real.exp (-(2 * Real.sqrt B)) * (1 / (1 - w)) := by ring
    _ ≤ Real.exp (-(2 * Real.sqrt B)) * (2 * Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hden (Real.exp_nonneg _)
    _ = 2 * Real.sqrt B * Real.exp (-(2 * Real.sqrt B)) := by ring

/-- The `fat` tail bound tends to zero. -/
theorem fatTail_tendsto :
    Tendsto (fun β : ℝ => 2 * Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) *
      Real.exp (-(2 * Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ)))) atTop (𝓝 0) := by
  have hB : Tendsto (fun β : ℝ => (⌈Real.sqrt β⌉₊ : ℝ)) atTop atTop := historyBudget_tendsto_atTop
  have hs : Tendsto (fun β : ℝ => 2 * Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hB).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs
  refine h.congr fun β => ?_
  simp only [Function.comp, pow_one]

end
end TiltedIsing.Impl.Interface
