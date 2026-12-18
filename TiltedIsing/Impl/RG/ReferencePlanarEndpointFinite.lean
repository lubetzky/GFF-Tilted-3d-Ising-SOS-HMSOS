-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarParameterChoice
public import TiltedIsing.Impl.RG.ReferencePlanarPeriodizedMarks
import Mathlib.Tactic

/-! # Finiteness of the planar endpoint estimate -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The explicit endpoint majorant is finite under its strict geometric reserves. -/
theorem referencePlanar_endpoint_majorant_ne_top
    (cS κr s : ℝ) (Bt : ℝ≥0∞) (g γ a : ℝ≥0∞)
    (hBt : Bt ≠ ⊤) (hg : g * γ⁻¹ < 1)
    (ha : a < 1) :
    ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
      (ENNReal.ofReal (s^(-2 : ℝ)) *
        ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
          (g * γ⁻¹) * (1 - g * γ⁻¹)⁻¹ * (1 - a)⁻¹))) ≠ ⊤ := by
  have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have : (3 / 4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    exact ne_of_gt (tsub_pos_iff_lt.mpr this)
  have hg' : g * γ⁻¹ ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
  have hgi : (1 - g * γ⁻¹)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hg))
  have hai : (1 - a)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr ha))
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top
              (ENNReal.add_ne_top.mpr ⟨hBt,
                ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt) hi⟩) hg') hgi) hai)))

/-- A bulk estimate by the endpoint majorant supplies the finiteness needed
for periodization and bounds the resulting chart by the same majorant. -/
theorem referencePlanar_periodize_le_endpoint_majorant
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cS : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (Bt : ℝ≥0∞) (g γ a : ℝ≥0∞) (hBt : Bt ≠ ⊤)
    (hg : g * γ⁻¹ < 1) (ha : a < 1)
    (hbound : V.normAt κ ρ s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κ^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) *
          ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (g * γ⁻¹) * (1 - g * γ⁻¹)⁻¹ * (1 - a)⁻¹)))) :
    ∃ hV : V.FiniteAt κ ρ s,
      ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV‖ ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κ^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) *
            ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
              (g * γ⁻¹) * (1 - g * γ⁻¹)⁻¹ * (1 - a)⁻¹))) := by
  have hfinite := referencePlanar_endpoint_majorant_ne_top cS κ s Bt g γ a hBt hg ha
  have hV : V.FiniteAt κ ρ s := hbound.trans_lt (lt_top_iff_ne_top.mpr hfinite)
  exact ⟨hV, (referencePlanar_periodize_norm_le V Γ θ hθ κ ρ s hκ hρ hs hV).trans hbound⟩

end TiltedIsing.Impl.RG
