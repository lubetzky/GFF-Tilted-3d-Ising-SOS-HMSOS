-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry

/-! # Planar bounds on the bare annulus of the stopped flow -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

/-- At the physical outer scale, the bare shell has the source shell
bounds and admits the enlarged momentum sampling plateau. Its bounds
use the unit initial normalization, independently of the later running
ratios (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.bareShellBounds
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let D := M.infrared
    let g := criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
    ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell 0) < Real.pi ∧
      ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ SourceRGShellBounds D 0 κ c₁ cΓ g := by
  intro D g
  have hp := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D 0).2
  refine ⟨lt_of_le_of_lt ?_ hp, ?_⟩
  · unfold jetEnlargedSamplingRadius
    have h := mul_le_mul_of_nonneg_right
      (le_max_right 1 ‖jetAdaptedMomentumInverse D‖)
      (show 0 ≤ 2 * infraredScale D.shell 0 from
        mul_nonneg (by norm_num) (div_pos D.shell.dStar.property (by positivity)).le)
    linarith only [h]
  · obtain ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, h⟩ := criticalCausalShells_sourceRGShellBounds D
    refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ?_⟩
    exact h (fun _ => 0) (fun _ => 1) rfl rfl (by simp) false 0
      (fun _ _ => by simpa only [abs_zero] using hε.le) 0 le_rfl

end TiltedIsing.Impl.Transfer
