-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
import Mathlib.Tactic

/-! # Cutoffs as native depths with a fractional top -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- Each admissible cutoff has a nonnegative native depth and a fractional top. -/
theorem packet8UV_exists_cutoffDepth (D : AdaptedInfraredCutoffData) (N : ℤ)
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N) :
    ∃ (j : ℕ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D) := by
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hR : packet7InitialRadius D = 2 * s := by
    unfold packet7InitialRadius s packet8UVLengthUnit
    ring
  rw [hR, gmt20NativeUVRadius, zpow_add_one₀ (by norm_num)] at hN
  have hsN : s ≤ (2 : ℝ)^N := by linarith
  have hlog : Real.logb 2 s ≤ (N : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hs).2
    simpa only [Real.rpow_intCast] using hsN
  let x : ℝ := (N : ℝ) - Real.logb 2 s
  have hx : 0 ≤ x := sub_nonneg.mpr hlog
  refine ⟨⌊x⌋₊, x - (⌊x⌋₊ : ℝ), sub_nonneg.mpr (Nat.floor_le hx), ?_, by ring⟩
  exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Nat.lt_floor_add_one x)

/-- All depth witnesses lie beyond any fixed threshold for sufficiently large cutoffs.
The conclusion is uniform in the fractional top. -/
theorem packet8UV_eventually_cutoffDepth_ge (D : AdaptedInfraredCutoffData) (m : ℕ) :
    ∀ᶠ N : ℤ in atTop, ∀ (j : ℕ) (θ : ℝ), θ ≤ 1 →
      (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D) → m ≤ j := by
  rw [eventually_atTop]
  let C := (m : ℝ) + 1 + Real.logb 2 (packet8UVLengthUnit D)
  refine ⟨⌈C⌉, fun N hN j θ hθ hd => ?_⟩
  have hN' : C ≤ (N : ℝ) := (Int.le_ceil C).trans (by exact_mod_cast hN)
  dsimp [C] at hN'
  exact_mod_cast (show (m : ℝ) ≤ (j : ℝ) by linarith)

