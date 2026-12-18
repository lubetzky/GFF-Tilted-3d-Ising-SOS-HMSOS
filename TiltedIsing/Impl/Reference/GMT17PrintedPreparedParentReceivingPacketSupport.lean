-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
import Mathlib.Tactic

/-! # The native incoming support in cell coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped ContDiff

/-- At positive shells the radius required by the engineering norm is
smaller than the folded physical radius, for all admissible charts. -/
theorem preparedParent_samplingRadius_eq_folded (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) :
    chartCellSamplingRadius D j = Real.sqrt 2 * (2 * Real.pi / 3) / (2 : ℝ) ^ j := by
  have hroot : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hpi := Real.pi_pos
  have hd : 2 * D.dStar.val ≤ Real.sqrt 2 * (2 * Real.pi / 3) :=
    (show 2 * D.dStar.val ≤ 2 * Real.pi / 3 by linarith [D.chart_radius]).trans
      (le_mul_of_one_le_left (by linarith) hroot)
  unfold chartCellSamplingRadius infraredScale
  rw [max_eq_left hj, max_eq_right]
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hd (by positivity : 0 ≤ (2 : ℝ) ^ j)

/-- The printed slow modes are exactly the open sampler ball after
folding. The cutoff vanishes on the boundary. -/
theorem preparedParent_folded_mem_allowedModes_iff (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (q : Momentum) :
    -chartCellMomentum q ∈ allowedModes j ↔ momentumNorm q < chartCellSamplingRadius D j := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hmul (x y : ℝ) : Real.sqrt 2 * x < Real.sqrt 2 * y ↔ x < y :=
    ⟨fun h => lt_of_mul_lt_mul_left h hpos.le, fun h => mul_lt_mul_of_pos_left h hpos⟩
  rw [preparedParent_samplingRadius_eq_folded D hj, chartCellMomentum_norm,
    mul_div_assoc, hmul, lt_div_iff₀ hp, mul_comm (momentumNorm _) ((2 : ℝ) ^ j)]
  change cutoffLift j (-chartCellMomentum q) ≠ 0 ↔ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  change theta width ((2 : ℝ) ^ (k + 1) * momentumNorm (-chartCellMomentum q)) ≠ 0 ↔ _
  let x := (2 : ℝ) ^ (k + 1) * momentumNorm (-chartCellMomentum q)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (momentumNorm_nonneg _)
  change theta width x ≠ 0 ↔ x < 2 * Real.pi / 3
  rw [theta_of_nonneg width_pos width_le_half_pi hx]
  have hc (t : ℝ) : cdf t = 0 ↔ t ≤ -1 := by
    refine ⟨fun h => ?_, cdf_zero⟩
    have he : cdf (-t) = 1 := by linarith [cdf_reflect t]
    have := (cdf_eq_one_iff (-t)).mp he
    linarith
  rw [Ne, hc, not_le, lt_div_iff₀ width_pos]
  unfold width
  constructor <;> intro h <;> linarith

/-- The ordered dual change of coordinates that inverts the folded
packet map. -/
private theorem unfoldCellMomentum_fold (p : Momentum) :
    -chartCellMomentum (-(p.1 + p.2, p.1 - p.2)) = p := by
  apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring

private theorem foldCellMomentum_unfold (q : Momentum) :
    (let p := -chartCellMomentum q; -(p.1 + p.2, p.1 - p.2)) = q := by
  apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring

/-- Every smooth density supported in the open cell ball is the folded
density of a printed packet. -/
@[expose] noncomputable def preparedParentPacketOfCellDensity (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (f : Momentum → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ q, f q ≠ 0 → momentumNorm q < chartCellSamplingRadius D j) : Packet j where
  density p := 2 * f (-(p.1 + p.2, p.1 - p.2))
  smooth := contDiff_const.mul (hf.comp (by fun_prop))
  supported := by
    intro p hp
    let q : Momentum := -(p.1 + p.2, p.1 - p.2)
    have hq : f q ≠ 0 := by
      intro he
      exact hp (by change 2 * f q = 0; rw [he, mul_zero])
    rw [← unfoldCellMomentum_fold p]
    exact (preparedParent_folded_mem_allowedModes_iff D hj q).mpr (hs q hq)

/-- The cell Jacobian and its inverse cancel on packet densities. -/
theorem preparedParentCellDensity_packetOfCellDensity (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (f : Momentum → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ q, f q ≠ 0 → momentumNorm q < chartCellSamplingRadius D j) :
    preparedParentCellDensity (preparedParentPacketOfCellDensity D hj f hf hs) = f := by
  funext q
  change (1 / 2 : ℂ) * (2 * f (let p := -chartCellMomentum q; -(p.1 + p.2, p.1 - p.2))) = f q
  rw [foldCellMomentum_unfold, ← mul_assoc]
  norm_num

/-- Positive-shell fast multipliers vanish at and beyond the incoming
printed cutoff boundary, including at a zero of the dressing divisor. -/
theorem preparedParent_fastMultiplier_lt_radius (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (z : ℂ) (w : Fin 2) {q : Momentum}
    (hq : chartCellMultiplier j z w q ≠ 0) :
    momentumNorm q < chartCellSamplingRadius D j := by
  let p := -chartCellMomentum q
  have hsh : shellLift j p ≠ 0 := by
    intro h
    exact hq (by simp [p, chartCellMultiplier_eq, h])
  have hcut : cutoffLift j p ≠ 0 := by
    intro h
    have hn := (chartInnerShell_radius_of_ne_zero hj hsh).2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hh := cutoff_mul_next (k + 1) p
    change cutoffLift (k + 1) p * cutoffLift (k + 1 + 1) p =
      cutoffLift (k + 1 + 1) p at hh
    rw [h, zero_mul] at hh
    exact hsh (by rw [shellLift, h, ← hh, sub_self])
  exact (preparedParent_folded_mem_allowedModes_iff D hj q).mp hcut

end TiltedIsing.Impl.Reference.GMT17Printed
