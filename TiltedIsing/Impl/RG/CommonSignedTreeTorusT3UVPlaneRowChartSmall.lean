-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartPatchGram
import Mathlib.Tactic

/-! # The cold-regime smallness of the chart mass in real form

The two ratio conditions `hb`, `hg` of `uvPlaneRows_chartMass_le_rate` are stated in `ℝ≥0∞`; here they are
derived from real inequalities. For `s` small there is a radius `t` with `8 ρ √s < t`, `2048 Cg s ≤ t²`
and `t ≤ tmax` (`uvPlane_radius_exists`); and a stretched exponential in `β^(2/5)` is eventually below any
positive bound (`uvPlane_eventually_expRate_le`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal Topology

/-- The ratio condition `hg` in real form. -/
theorem uvPlane_hg_of_real {t Cg s : ℝ} (ht : 0 < t) (hCg : 0 ≤ Cg) (hs : 0 ≤ s)
    (h : 2048 * Cg * s ≤ t ^ 2) :
    1024 * (ENNReal.ofReal t)⁻¹ ^ 2 * ENNReal.ofReal (Cg * s) ≤ 2⁻¹ := by
  have h1 : (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal t⁻¹ := (ENNReal.ofReal_inv_of_pos ht).symm
  have h2 : (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 := by simp
  have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have ht2 : 0 < t ^ 2 := by positivity
  rw [h1, h2, h3, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_pow, show 1024 * (t ^ 2)⁻¹ * (Cg * s) = (1024 * Cg * s) / t ^ 2 by ring,
    div_le_iff₀ ht2]
  linarith

/-- The ratio condition `hb` in real form. -/
theorem uvPlane_hb_of_real {t s Ci mag c₀ : ℝ} (ht : 0 < t) (hs : 0 < s) (hCi : 0 ≤ Ci)
    (hmag : 0 ≤ mag) (hc₀ : 0 ≤ c₀)
    (h : 1024 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag) ≤ t ^ 2 / 2) :
    512 * (ENNReal.ofReal t)⁻¹ ^ 2 * (2 * ((Fintype.card JetLeg : ℝ≥0∞) *
        ENNReal.ofReal (Ci / s))) *
      (ENNReal.ofReal c₀ + (ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag)) / 2) ≤ 2⁻¹ := by
  have ht2 : 0 < t ^ 2 := by positivity
  have h3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hCs : 0 ≤ Ci / s := div_nonneg hCi hs.le
  have hq : 0 ≤ (Fintype.card JetLeg : ℝ) := Nat.cast_nonneg _
  have h14 : 0 ≤ 14 * s * mag := by positivity
  have e1 : (ENNReal.ofReal t)⁻¹ ^ 2 = ENNReal.ofReal (t⁻¹ ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos ht]
  have e2 : (ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag)) / 2 =
      ENNReal.ofReal (t ^ 2 * (14 * s * mag) / 2) := by
    rw [← ENNReal.ofReal_mul ht2.le, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have e3 : (512 : ℝ≥0∞) * ENNReal.ofReal (t⁻¹ ^ 2) *
      (2 * ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci / s))) =
      ENNReal.ofReal (512 * t⁻¹ ^ 2 * (2 * ((Fintype.card JetLeg : ℝ) * (Ci / s)))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hq]
    simp
  rw [e1, e2, e3, ← ENNReal.ofReal_add hc₀ (by positivity), ← ENNReal.ofReal_mul (by positivity), h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : 512 * t⁻¹ ^ 2 * (2 * ((Fintype.card JetLeg : ℝ) * (Ci / s))) *
      (c₀ + t ^ 2 * (14 * s * mag) / 2) =
      (1024 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag)) / t ^ 2 := by
    field_simp
    ring
  rw [hexp, div_le_iff₀ ht2]
  linarith

/-- A radius `t` for `s` small: `8 ρ √s < t`, `2048 Cg s ≤ t²` and `t ≤ tmax`. -/
theorem uvPlane_radius_exists {ρ Cg tmax : ℝ} (hρ : 0 < ρ) (hCg : 0 ≤ Cg) (htmax : 0 < tmax) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ t : ℝ, 0 < t ∧ t ≤ tmax ∧
      8 * (ρ * Real.sqrt s / t) < 1 ∧ 2048 * Cg * s ≤ t ^ 2 := by
  set A : ℝ := 9 * ρ + Real.sqrt (2048 * Cg) with hA
  have hA0 : 0 < A := by
    have : 0 ≤ Real.sqrt (2048 * Cg) := Real.sqrt_nonneg _
    rw [hA]; positivity
  refine ⟨(tmax / A) ^ 2, by positivity, fun s hs hs0 => ?_⟩
  have hsq : Real.sqrt s ≤ tmax / A := by
    calc Real.sqrt s ≤ Real.sqrt ((tmax / A) ^ 2) := Real.sqrt_le_sqrt hs0
      _ = tmax / A := Real.sqrt_sq (by positivity)
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  refine ⟨A * Real.sqrt s, by positivity, ?_, ?_, ?_⟩
  · calc A * Real.sqrt s ≤ A * (tmax / A) := mul_le_mul_of_nonneg_left hsq hA0.le
      _ = tmax := by field_simp
  · have : ρ * Real.sqrt s / (A * Real.sqrt s) = ρ / A := by field_simp
    rw [this, ← mul_div_assoc, div_lt_one hA0]
    have : 0 ≤ Real.sqrt (2048 * Cg) := Real.sqrt_nonneg _
    rw [hA]; nlinarith
  · have h1 : 2048 * Cg ≤ A ^ 2 := by
      have h2 : Real.sqrt (2048 * Cg) ^ 2 = 2048 * Cg := Real.sq_sqrt (by positivity)
      have : 0 ≤ Real.sqrt (2048 * Cg) := Real.sqrt_nonneg _
      rw [hA]; nlinarith [sq_nonneg ρ, mul_nonneg hρ.le this]
    have h3 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    calc 2048 * Cg * s ≤ A ^ 2 * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ = (A * Real.sqrt s) ^ 2 := by rw [mul_pow, h3]

/-- A stretched exponential in `β ^ (2/5)` is eventually below any positive bound. -/
theorem uvPlane_eventually_expRate_le {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, C * Real.exp (-c * Real.rpow β (2 / 5)) ≤ ε := by
  have h1 : Tendsto (fun β : ℝ => Real.rpow β (2 / 5)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun β : ℝ => -c * Real.rpow β (2 / 5)) atTop atBot :=
    h1.const_mul_atTop_of_neg (by linarith : -c < 0)
  have h3 : Tendsto (fun β : ℝ => C * Real.exp (-c * Real.rpow β (2 / 5))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_atBot.comp h2).const_mul C
  rw [mul_zero] at h3
  exact h3.eventually (ge_mem_nhds hε)

end TiltedIsing.Impl.RG.Packet3
