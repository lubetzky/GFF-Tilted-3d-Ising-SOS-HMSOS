-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.HalfRate
import Mathlib.Tactic

/-! # Analytic amplitude of the native half-rate -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The normalized densities have a holomorphic limit on the same disc.
The additive estimate keeps the factor of the complex coupling. -/
theorem ComplexHalfRateOn.exists_analytic_amplitude {ι : Type*} {q : ι → ℂ → ℕ → ℂ}
    {r C : ℝ} {rho : ι → ℂ → ℂ} (h : ComplexHalfRateOn q r C rho)
    (hr : 0 < r) (hC : 0 ≤ C) (i : ι) :
    ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, b g ≠ 0 ∧ ‖b g - 1‖ ≤ C * ‖g‖ ∧
        ∀ j, ‖q i g j / rho i g ^ j - b g‖ ≤
          (1 + C * r) * C * ‖g‖ * decay (1 / 2) ^ j := by
  classical
  let v (j : ℕ) (g : ℂ) := q i g j / rho i g ^ j
  let M := (1 + C * r) * C
  have hM : 0 ≤ M := by positivity
  have hpoint (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
      ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ C * ‖g‖ ∧
        ∀ j, ‖v j g - b‖ ≤ M * ‖g‖ * decay (1 / 2) ^ j := by
    obtain ⟨hρ, _, _, b, hb, hclose, e, he⟩ := (h i).2.2.2 g hg
    have hbn : ‖b‖ ≤ 1 + C * r := by
      calc
        ‖b‖ = ‖1 + (b - 1)‖ := by ring_nf
        _ ≤ 1 + ‖b - 1‖ := by simpa using norm_add_le (1 : ℂ) (b - 1)
        _ ≤ 1 + C * ‖g‖ := add_le_add le_rfl hclose
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hC)
    refine ⟨b, hb, hclose, fun j => ?_⟩
    have hpow := pow_ne_zero j (norm_pos_iff.mp (rootRadius_pos.trans_le hρ))
    have hv : v j g = b * (1 + e j) := by
      apply (div_eq_iff hpow).mpr
      rw [(he j).1, mul_right_comm]
    rw [hv, mul_add, mul_one, add_sub_cancel_left, norm_mul]
    exact (mul_le_mul hbn (he j).2 (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
  let b (g : ℂ) := if hg : g ∈ ball (0 : ℂ) r then (hpoint g hg).choose else 0
  have hb (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
      b g ≠ 0 ∧ ‖b g - 1‖ ≤ C * ‖g‖ ∧
        ∀ j, ‖v j g - b g‖ ≤ M * ‖g‖ * decay (1 / 2) ^ j := by
    simpa only [b, dif_pos hg] using (hpoint g hg).choose_spec
  have htail : Tendsto (fun j : ℕ => M * r * decay (1 / 2) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one halfRate_pos.le halfRate_lt_one :
        Tendsto (fun j : ℕ => decay (1 / 2) ^ j) atTop (𝓝 0))
  have hunif : TendstoUniformlyOn v b atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htail.eventually (gt_mem_nhds hε)] with j hj g hg
    rw [dist_comm, dist_eq_norm]
    exact ((hb g hg).2.2 j).trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hM)
        (pow_nonneg halfRate_pos.le _)) hj)
  have hdiff := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun j => ((h i).2.2.1 j).differentiableOn) isOpen_ball
  exact ⟨b, hdiff.analyticOnNhd isOpen_ball, hb⟩

end TiltedIsing.Impl.Reference.Packet7R1
