-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartSmall
import Mathlib.Tactic

/-! # The radius `t` of the readback rows is compatible with the unit-one gauge

For `s` below a cap depending only on `p, η, ρ, Cg` and a bound `Mb` of the external mass, there is a
radius `t > 0` with the size-reserve condition `hrad` of the activity at radius `2 t`, the ratio
`8 ρ √s / t < 1` of the chart series and the cold condition `2048 Cg s ≤ t²`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The three conditions on the radius `t` are simultaneously satisfiable for `s` small. -/
theorem uvPlane_radius_choice {p η ρ Cg Mb : ℝ} (hη : 0 < η) (hηp : η < p / 8) (hρ : 0 < ρ)
    (hCg : 0 ≤ Cg) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (s Mx : ℝ), 0 < s → s ≤ s₀ → Mx ≤ Mb → ∃ t : ℝ, 0 < t ∧
      η + 2 * (((2 * t * max 1 Mx) * 2) * Real.exp 1) ≤ p / 8 ∧
      8 * (ρ * Real.sqrt s / t) < 1 ∧ 2048 * Cg * s ≤ t ^ 2 := by
  have hm : 0 < max 1 Mb := lt_max_of_lt_left one_pos
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have htmax : 0 < (p / 8 - η) / (8 * Real.exp 1 * max 1 Mb) := by
    apply div_pos (by linarith); positivity
  obtain ⟨s₀, hs₀, h⟩ := uvPlane_radius_exists hρ hCg htmax
  refine ⟨s₀, hs₀, fun s Mx hs hs0 hMx => ?_⟩
  obtain ⟨t, ht, htm, hr, hg⟩ := h s hs hs0
  refine ⟨t, ht, ?_, hr, hg⟩
  have hmx : max 1 Mx ≤ max 1 Mb := max_le_max le_rfl hMx
  have h1 : t * (8 * Real.exp 1 * max 1 Mb) ≤ p / 8 - η := by
    rw [le_div_iff₀ (by positivity)] at htm
    exact htm
  have h2 : 2 * (((2 * t * max 1 Mx) * 2) * Real.exp 1) = 8 * Real.exp 1 * t * max 1 Mx := by ring
  have h3 : 8 * Real.exp 1 * t * max 1 Mx ≤ 8 * Real.exp 1 * t * max 1 Mb :=
    mul_le_mul_of_nonneg_left hmx (by positivity)
  rw [h2]
  nlinarith

end TiltedIsing.Impl.RG.Packet3
