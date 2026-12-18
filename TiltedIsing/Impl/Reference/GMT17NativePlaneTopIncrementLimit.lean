-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopIncrement
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits

/-! # The bare top-shell increment at second order

The coefficient is the absolutely convergent quadratic quartic sum
minus twice the linear kinetic sum. The coefficient of the ratio
square is of higher order.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter Topology

/-- The actual first normalized quartic increment divided by the
bare coordinate squared tends to the signed combination of rooted
coefficients. -/
theorem planeTopScaledIncrement_tendsto :
    Tendsto (fun a : ℝ =>
      let z := planeRatio (planeFastContribution 0 (planeBare a))
      ((planeEll (planeFastContribution 0 (planeBare a)) -
        (bareCoordinate a : ℂ) * (2 * z + z ^ 2)) / (1 + z) ^ 2) /
        (bareCoordinate a : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (planeTopQuadraticEllCoeff - 2 * planeTopLinearRatioCoeff)) :=
  planeTopScaledIncrement_tendsto_of_readout_limits
    planeTopNormalizedEll_tendsto planeTopNormalizedRatio_tendsto

end TiltedIsing.Impl.Reference.GMT17Native
