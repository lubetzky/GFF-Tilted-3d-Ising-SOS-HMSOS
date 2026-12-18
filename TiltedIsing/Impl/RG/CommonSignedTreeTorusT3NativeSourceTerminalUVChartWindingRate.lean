-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # A common winding rate for the omitted planar size cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- A rate fixed from the temperature family suffices for the omitted
planar size tail at every active temperature and every torus. -/
theorem physicalT3_uvPlanarOmitted_rate_le_of_family
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ c > 0, ∀ {β : ℝ} (_ : β ∈ (F.slice β).betaRange)
      (T : RGTorusShape) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      c * Real.sqrt ((T.scale : ℝ) * s) ≤
        σ * min (F.slice β).cstar (18*(F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) := by
  let H := max 1 F.shapeConstant
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  let c := σ * min F.cstar (18*H)⁻¹
  refine ⟨c, mul_pos hσ (lt_min F.cstar_pos (inv_pos.mpr (by positivity))), ?_⟩
  intro β hβ T s hs hs₁
  have hshape : (F.slice β).shapeConstant ≤ H :=
    (F.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hconst : c ≤ σ * min (F.slice β).cstar (18*(F.slice β).shapeConstant)⁻¹ := by
    refine mul_le_mul_of_nonneg_left (min_le_min (F.cstar_bound β hβ) ?_) hσ.le
    exact inv_anti₀ (by positivity [(F.slice β).shapeConstant_pos])
      (mul_le_mul_of_nonneg_left hshape (by norm_num))
  have hN : (1 : ℝ) ≤ T.scale := by exact_mod_cast Nat.succ_le_of_lt T.scale.property
  have hN₀ : (0 : ℝ) ≤ T.scale := zero_le_one.trans hN
  have hSqrt : Real.sqrt ((T.scale : ℝ) * s) ≤ T.scale := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hN₀, ?_⟩
    calc
      _ ≤ (T.scale : ℝ) * 1 := mul_le_mul_of_nonneg_left hs₁ hN₀
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hN hN₀
  exact (mul_le_mul_of_nonneg_left hSqrt (by dsimp only [c]; positivity [F.cstar_pos])).trans
    (mul_le_mul_of_nonneg_right hconst hN₀)

end TiltedIsing.Impl.RG.Packet3
