-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeWinding
import TiltedIsing.Impl.Transfer.WitnessLastModeFieldScale
import Mathlib.Tactic

/-! # Complete-degree truncation on the physical shifted grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The physical two-flavour grid has enough modes for its omitted
complete degrees to fit the vacuum winding bound. The exponent is
common over bounded shapes, unit twists, and shells below the fixed
outer radius (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_physicalVacuumDegreeTail_le_winding
    (H ρ ρ' s₀ : ℝ) (hH : 0 < H) (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (hs₀ : 0 < s₀) :
    ∃ c > 0, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ {d : ℕ} (_grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
        (s : ℝ), 0 ≤ s → s ≤ s₀ →
        (ρ / ρ') ^ (2 * d + 2) ≤ Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s)) := by
  have hρ'₀ := hρ.trans hρ'
  obtain ⟨c, hc, htail⟩ := witnessLastMode_vacuumDegreeTail_le_winding
    (ρ / ρ') (4 / H ^ 2) s₀ (div_pos hρ hρ'₀) ((div_lt_one hρ'₀).mpr hρ')
    (by positivity) hs₀
  refine ⟨c, hc, ?_⟩
  intro T hT d grid s hs hs'
  have hN : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hv : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hd : (d : ℝ) = 2 * (rgTorusVolume T : ℝ) := by
    exact_mod_cast (witnessLastMode_vacuumGridDimension _ grid).trans
      (congrArg (2 * ·) (witnessLastMode_card_modeQuotient T))
  have h := (div_le_iff₀ hv).mp (witnessLastMode_inverseVolume_le T H hT)
  have hsize : (4 / H ^ 2) * (T.scale : ℝ) ≤ d := by
    rw [hd, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hH 2)]
    nlinarith [mul_nonneg (show 0 ≤ (T.scale : ℝ) by positivity) (sub_nonneg.mpr hN)]
  exact htail T.scale s d hN hs hs' hsize

end TiltedIsing.Impl.Transfer
