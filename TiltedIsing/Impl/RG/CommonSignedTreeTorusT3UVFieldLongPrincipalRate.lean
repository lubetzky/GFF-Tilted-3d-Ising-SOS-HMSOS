-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Spatial rate reserves for the ordered principal receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The working-rate cap in the joint selector leaves three times the
chart absorption coefficient under each of its component rate caps. -/
theorem uvLongPrincipal_three_mul_le_of_workRateCap
    {K D m : ℝ} (hD : 0 < D) (hm : 0 ≤ m)
    (hK : K ≤ m / (Real.rpow 2 (3/4 : ℝ) * D)) :
    3 * (D * K / 2) ≤ m := by
  have hp : (3/2 : ℝ) ≤ Real.rpow 2 (3/4 : ℝ) := by
    by_contra! hl
    have hpow := pow_lt_pow_left₀ hl (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (by decide : 4 ≠ 0)
    change ((2 : ℝ) ^ (3/4 : ℝ)) ^ (4 : ℕ) < (3/2 : ℝ) ^ (4 : ℕ) at hpow
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show (3/4 : ℝ) * (4 : ℕ) = 3 by norm_num] at hpow
    norm_num at hpow
  have hp₀ : 0 < Real.rpow 2 (3/4 : ℝ) := (by norm_num : (0 : ℝ) < 3/2).trans_le hp
  have hmul := (le_div_iff₀ (mul_pos hp₀ hD)).mp hK
  by_cases hK₀ : 0 ≤ K
  · have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hD.le hK₀)
    nlinarith only [h, hmul]
  · have h := mul_nonpos_of_nonneg_of_nonpos hD.le (le_of_not_ge hK₀)
    linarith

/-- The principal line and receiving estimates use the same unabsorbed
shell rate. The explicit receiver rate leaves a strict gap for the pin sum. -/
theorem uvLongPrincipal_halfScale_receiverRate_of_three_mul_le
    {a s κres exterior : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hRes : 3 * a ≤ κres) (hExt : 3 * a * Real.sqrt s ≤ exterior) :
    let b := (3/2) * a * Real.sqrt s
    2 * a * Real.sqrt (s/2) < b ∧ b ≤ exterior ∧
      2 * b ≤ κres * Real.sqrt s ∧ 2 * (a * Real.sqrt (s/2)) ≤ κres * Real.sqrt s := by
  intro b
  have hRoot : √s = √(s/2) * √2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ s/2)]
    congr 1
    ring
  have hTwo : (4/3 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hPos := mul_pos ha (Real.sqrt_pos.mpr (half_pos hs))
  have hGap : 2 * a * √(s/2) < b := by
    have h := mul_lt_mul_of_pos_right hTwo hPos
    dsimp only [b]
    rw [hRoot]
    nlinarith only [h]
  have hExt₁ := mul_le_mul_of_nonneg_right (show (3/2 : ℝ) ≤ 3 by norm_num)
    (mul_nonneg ha.le (Real.sqrt_nonneg s))
  have hRes₁ := mul_le_mul_of_nonneg_right hRes (Real.sqrt_nonneg s)
  have hRes₂ : 2 * b ≤ κres * Real.sqrt s := by dsimp only [b]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨hGap, (show b ≤ 3 * a * Real.sqrt s by dsimp only [b]; linarith).trans hExt, hRes₂, ?_⟩
  linarith

/-- A cap chosen before the physical member pays both patch Gram margins
and the arity charge at half scale. The constant E bounds the external mass times the number of jets. -/
theorem uvLongPrincipal_scaleCap_of_positive
    {support E Cg ρ A K η p : ℝ} (hSupport : 0 < support) (hE : 0 < E) (hCg : 0 < Cg)
    (hρ : 0 < ρ) (hA : 0 < A) (hK : 0 < K) (hη : 0 < η) (hp : 0 < p) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ s : ℝ, 0 < s → s ≤ cap →
      4 * support * s / Real.pi ≤ η / 16 ∧
      6 * E^2 * Cg * s ≤ 21 * η^2 / 256 ∧
      (ρ * Real.sqrt (s/2) * A) * K ≤ p/16 := by
  let x := η * Real.pi / (64 * support)
  let y := (21 * η^2 / 256) / (6 * E^2 * Cg)
  let z := (p/16) / (ρ*A*K)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨min x (min y (z^2)), lt_min hx (lt_min hy (pow_pos hz _)), ?_⟩
  intro s hs hcap
  have hsx := hcap.trans (min_le_left x (min y (z^2)))
  have hsy := (hcap.trans (min_le_right x (min y (z^2)))).trans (min_le_left y (z^2))
  have hsz := (hcap.trans (min_le_right x (min y (z^2)))).trans (min_le_right y (z^2))
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ Real.pi_pos).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 64 * support)).mp hsx
    linarith only [h]
  · calc
      6 * E^2 * Cg * s = s * (6 * E^2 * Cg) := mul_comm _ _
      _ ≤ 21 * η^2 / 256 := (le_div_iff₀ (by positivity)).mp hsy
  · have hhalf : s/2 ≤ z^2 := by linarith
    have h := (Real.sqrt_le_sqrt hhalf).trans_eq (Real.sqrt_sq hz.le)
    have hg := (le_div_iff₀ (by positivity : 0 < ρ*A*K)).mp h
    calc
      (ρ * Real.sqrt (s/2) * A) * K = Real.sqrt (s/2) * (ρ*A*K) := by ring
      _ ≤ p/16 := hg

end TiltedIsing.Impl.RG.Packet3
