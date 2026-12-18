-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgProjection

import TiltedIsing.Impl.Probability.SeparatedIncrementHmsosMoment
import TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness

/-! # Deriving the coefficient RG theorem from its core and the local limit input -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Height TiltedIsing.Impl.Probability

theorem coefficientRgTheoremV2_of_core (hcore : CoefficientRgCoreV2)
    (hH3 : DiagonalLocalLimitStatement) : CoefficientRgTheoremV2 := by
  intro F hF
  obtain ⟨hsector, htail⟩ := hcore F hF
  refine ⟨?_, htail⟩
  filter_upwards [hsector] with β hβ
  intro x y hx
  obtain ⟨hb, ν, hlim, hmix, hsecond, σ, hσ, L, hvar, hgff⟩ := hβ x y hx
  refine ⟨hb, ν, hlim, hmix, hsecond, σ, hσ, L, hvar, hgff, ?_⟩
  apply hH3
  · exact hmsosDiagonalHeightLaw_centered_root ν
  · exact (hmsosDiagonalHeightLaw_stationaryBoundedGradient ν).stationary
  · exact hvar
  · exact hgff

end TiltedIsing.V2

end
