-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeCutoffs
public import TiltedIsing.Impl.Reference.GMT17NativeBareAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TiltedIsing.External.Defs.GMT17PrintedMomentum
public import TiltedIsing.External.Defs.GMT17PrintedAllowedModes
public import TiltedIsing.External.Defs.GMT17PrintedPacket
public import TiltedIsing.External.Defs.GMT17PrintedProbe
public import TiltedIsing.External.Defs.GMT17PrintedAction
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Tests of the printed zero-source effective potential

Use central representatives for the relative torus momenta. The support of
the product top and each dilated radial cutoff lies strictly inside the central
cell, so packets can be written as smooth functions on the lift.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- The relative packet in position space. With the Fourier transform
of (6.18), p. 49, its inverse character has the negative sign. -/
noncomputable def packetAt {j : ℕ} (b : Packet j) (x : GMT17Native.Position) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
    ∫ p, GMT17Native.positionCharacter (-p) x * b.density p

/-- Restore the Fermi phase in (6.5), pp. 46–47. -/
noncomputable def phasedPacketAt {j n : ℕ} (q : Probe j n) (i : Fin n)
    (x : GMT17Native.Position) : ℂ :=
  GMT17Native.fermiPhase (q.color i) x * packetAt (q.packet i) x

theorem isOpen_allowedModes (j : ℕ) : IsOpen (allowedModes j) :=
  isOpen_ne_fun (GMT17Native.cutoffLift_gevrey j).1.continuous continuous_const

theorem zero_mem_allowedModes (j : ℕ) : (0 : Momentum) ∈ allowedModes j := by
  have h : GMT17Native.topFactor 0 = 1 := by
    exact (GMT17NativeShell.theta_one_iff GMT17NativeShell.width_pos
      GMT17NativeShell.width_le_half_pi (x := 0) le_rfl).mpr
      (by unfold GMT17NativeShell.width; linarith [Real.pi_pos])
  change GMT17Native.cutoffLift j 0 ≠ 0
  cases j with
  | zero => simp [GMT17Native.cutoffLift, GMT17Native.topLift, h]
  | succ j =>
    simpa [GMT17Native.cutoffLift, GMT17NativeShell.cutoff,
      TiltedIsing.Impl.RG.momentumNorm, GMT17Native.topFactor] using
      (show GMT17Native.topFactor 0 ≠ 0 by rw [h]; norm_num)

/-- The cutoff's active central lift lies away from each torus seam. -/
theorem allowedModes_abs_lt (j : ℕ) {p : Momentum} (hp : p ∈ allowedModes j) :
    |p.1| < 2 * Real.pi / 3 ∧ |p.2| < 2 * Real.pi / 3 := by
  change GMT17Native.cutoffLift j p ≠ 0 at hp
  cases j with
  | zero =>
    change GMT17Native.topFactor p.1 * GMT17Native.topFactor p.2 ≠ 0 at hp
    exact ⟨lt_of_not_ge (fun h => hp (by rw [GMT17Native.topFactor_zero h, zero_mul])),
      lt_of_not_ge (fun h => hp (by rw [GMT17Native.topFactor_zero h, mul_zero]))⟩
  | succ j =>
    let r := TiltedIsing.Impl.RG.momentumNorm p
    have hr : r < 2 * Real.pi / 3 := by
      by_contra! h
      apply hp
      change GMT17NativeShell.theta GMT17NativeShell.width ((2 : ℝ) ^ (j + 1) * r) = 0
      apply GMT17NativeShell.theta_zero GMT17NativeShell.width_pos
        GMT17NativeShell.width_le_half_pi
      have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        (n := j + 1)) (TiltedIsing.Impl.RG.momentumNorm_nonneg p)
      unfold GMT17NativeShell.width
      change 1 * r ≤ _ at hm
      linarith
    obtain ⟨h₁, h₂⟩ := GMT17Native.coord_le_momentumNorm p
    exact ⟨h₁.trans_lt hr, h₂.trans_lt hr⟩

theorem Packet.hasCompactSupport {j : ℕ} (b : Packet j) : HasCompactSupport b.density := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Momentum) (2 * Real.pi / 3))
  intro p hp
  obtain ⟨h₁, h₂⟩ := allowedModes_abs_lt j (b.supported hp)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h₁.le h₂.le

theorem continuous_inverseCharacter (x : GMT17Native.Position) :
    Continuous (fun p : Momentum => GMT17Native.positionCharacter (-p) x) := by
  unfold GMT17Native.positionCharacter
  fun_prop

theorem Packet.integrable_inverseFourier {j : ℕ} (b : Packet j) (x : GMT17Native.Position) :
    Integrable (fun p => GMT17Native.positionCharacter (-p) x * b.density p) :=
  ((continuous_inverseCharacter x).mul b.smooth.continuous).integrable_of_hasCompactSupport
    b.hasCompactSupport.mul_left

end TiltedIsing.Impl.Reference.GMT17Printed
