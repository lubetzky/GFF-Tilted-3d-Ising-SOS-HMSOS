-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import Mathlib.Tactic

/-! # Periodic samples of the two opposite transfer momenta -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter GMT20Parameters
open scoped Topology

/-- Round an adapted plane momentum on the periodic transfer grid. The
second label uses the negative of this same transfer. -/
@[expose] noncomputable def packet8RoundedTransfer (L : ℝ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊p.1 / (2 * Real.pi / L)⌋, ⌊p.2 / (2 * Real.pi / L)⌋)

@[simp] theorem packet8RoundedTransfer_zero (L : ℝ) : packet8RoundedTransfer L 0 = 0 := by
  simp [packet8RoundedTransfer]

private theorem norm_floorTransfer_sub_le {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ‖2 * Real.pi / L * (⌊x / (2 * Real.pi / L)⌋ : ℤ) - x‖ ≤ 2 * Real.pi / L := by
  let a := 2 * Real.pi / L
  have ha : 0 < a := by dsimp [a]; positivity
  have hl := mul_le_mul_of_nonneg_right (Int.floor_le (x / a)) ha.le
  have hu := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / a)) ha
  rw [div_mul_cancel₀ _ ha.ne'] at hl hu
  change ‖a * (⌊x / a⌋ : ℤ) - x‖ ≤ a
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The paired adapted transfers approach the chosen plane momentum and
its negative. Taking the opposite integer transfer enforces exact
momentum balance at every finite volume. -/
theorem tendsto_packet8RoundedTransfer_modes (p : ℝ × ℝ) :
    (Tendsto (fun L => packet7C3WardPeriodicMode L (packet8RoundedTransfer L p))
      atTop (𝓝 p)) ∧
    (Tendsto (fun L => packet7C3WardPeriodicMode L (-packet8RoundedTransfer L p))
      atTop (𝓝 (-p))) := by
  have hmesh : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpos : Tendsto (fun L => packet7C3WardPeriodicMode L (packet8RoundedTransfer L p))
      atTop (𝓝 p) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hmesh
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [Prod.norm_def, max_le_iff]
    exact ⟨norm_floorTransfer_sub_le hL p.1, norm_floorTransfer_sub_le hL p.2⟩
  refine ⟨hpos, hpos.neg.congr fun L => ?_⟩
  ext <;> simp [packet7C3WardPeriodicMode]

/-- The same integer transfer is sampled in the original Ward units and
in the position-history units, whose period is scaled by the chart. -/
theorem packet8RoundedTransfer_mul_period {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (p : ℝ × ℝ) :
    packet8RoundedTransfer (a * L) (a⁻¹ • p) = packet8RoundedTransfer L p := by
  have h (x : ℝ) : a⁻¹ * x / (2 * Real.pi / (a * L)) = x / (2 * Real.pi / L) := by
    field_simp [ha.ne', hL.ne', Real.pi_ne_zero]
  simp only [packet8RoundedTransfer, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h]

/-- Shifting an antiperiodic fermion label by a periodic transfer changes
its momentum by the sampled transfer. The half-period offset cancels. -/
theorem adaptedMode_add_packet8Transfer (L : ℝ) (a n : ℤ × ℤ) :
    adaptedMode L (a + n) = adaptedMode L a + packet7C3WardPeriodicMode L n := by
  ext <;> simp [adaptedMode, packet7C3WardPeriodicMode] <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
