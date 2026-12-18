-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParametersCutoff
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import Mathlib.Tactic

/-! # A source-selected torus cutoff exists

The profile-generated cutoff has an external support radius `2d`.  Choosing `d` below one
quarter of `firstIntegrationBoundaryScale` proves that this support lies strictly inside the
Fourier boundary, so the added field of `TorusFirstStepCutoff` is inhabited by the source cutoff
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

noncomputable section

/-- A positive radius below the source profile scale and one quarter of the Fourier-boundary
scale. -/
@[expose] def torusFirstStepSourceCutoffRadius (w : LiquidHoneycombWeights) : ℝ :=
  min (min (liquidRootAngle₁ w / 8) (firstIntegrationBoundaryScale w / 4)) (1 / 2)

/-- The actual profile cutoff package is inhabited for every positive liquid slope.  Its
external-support field is proved at the profile's support radius `2d`, rather than assumed. -/
@[expose] noncomputable def torusFirstStepSourceCutoff
    (w : LiquidHoneycombWeights) : TorusFirstStepCutoff := by
  let d := torusFirstStepSourceCutoffRadius w
  have hanglePos : 0 < liquidRootAngle₁ w := (liquidRootAngles_mem_Ioo w).1.1
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hdangle : 0 < liquidRootAngle₁ w / 8 := by positivity
  have hdsmall : 0 < firstIntegrationBoundaryScale w / 4 := by positivity
  have hdhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hd : 0 < d := by
    dsimp [d, torusFirstStepSourceCutoffRadius]
    exact lt_min (lt_min hdangle hdsmall) hdhalf
  have hdangle' : d ≤ liquidRootAngle₁ w / 4 := by
    dsimp [d, torusFirstStepSourceCutoffRadius]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith [hanglePos]))
  have hdboundary : d ≤ firstIntegrationBoundaryScale w / 4 := by
    dsimp [d, torusFirstStepSourceCutoffRadius]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hdhalf' : d ≤ 1 / 2 := by
    dsimp [d, torusFirstStepSourceCutoffRadius]
    exact min_le_right _ _
  have h2d : 2 * d < firstIntegrationBoundaryScale w := by
    have hquarter : 2 * d ≤ firstIntegrationBoundaryScale w / 2 := by
      nlinarith [hdboundary]
    linarith [hboundary]
  have hdb : d < firstIntegrationBoundaryScale w := by
    linarith
  let C := firstParametersCutoff w d hd hdangle'
  refine ⟨C, firstParametersProfile, ?_, hdb, h2d, hdhalf'⟩
  exact firstParametersCutoff_usesProfile w d hd hdangle'

/-! ## Cutoff-field nonvacuity

`torusFirstStepSourceCutoff w` is a compiled `TorusFirstStepCutoff` constructed from
`firstParametersCutoff w d hd hsmall` and `firstParametersProfile`.

- The fixed positive liquid weights are `w`.
- The profile selection is `firstParametersCutoff_usesProfile w d hd hsmall`.
- The internal fast support field is `d < firstIntegrationBoundaryScale w`.
- The added external support field is proved as `2 * d < firstIntegrationBoundaryScale w`.
- The radius field is `d ≤ 1/2`; `d ≤ liquidRootAngle₁ w / 4` supplies the source-selected
  small-radius condition.
- Source: Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the profile support is inside the Fourier square.
-/

end
end TiltedIsing.Impl.RG
