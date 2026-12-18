-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopIncrementLimit
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableIncrement
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSexticTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairTableBridge
import Mathlib.Tactic

/-! # Nonzero first increment for the measured GMT17 plane recursion

The coefficient follows from the bare top shell in (6.50)–(6.52)
and the signed extraction and normalization in (6.33), (6.46)–(6.48).
The claim applies to every trajectory witness at the stated coupling.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The actual second-order increment coefficient equals the positive
integral of its evaluated signed displacement tables. -/
theorem planeTopQuadraticEllCoeff_sub_two_linearRatio_eq_incrementIntegral :
    planeTopQuadraticEllCoeff - 2 * planeTopLinearRatioCoeff = (planeTopIncrementIntegral : ℂ) := by
  rw [planeTopQuadraticEllCoeff_eq_canonical, planeTopLinearRatioCoeff_eq_kineticTable,
    planeTopSexticCanonical_eq_table]
  have hfac : ((2 * 16 ^ 2 * 24 : ℂ)⁻¹) = (1 / (2 * 16 ^ 2) : ℂ) * (24 : ℂ)⁻¹ := by
    norm_num
  rw [hfac, mul_assoc, planeTopPairCanonical_eq_table]
  exact topSignedTables_eq_incrementIntegral

/-- The first normalized quartic differs from its bare value at all
sufficiently small nonzero real plaquette couplings for which a plane
trajectory exists. The radius is independent of the witness. -/
theorem HasPlaneTrajectory.first_ne_initial :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPlaneTrajectory a w → w 1 ≠ w 0 :=
  HasPlaneTrajectory.first_ne_initial_of_top_coefficient planeTopNormalizedEll_tendsto
    planeTopNormalizedRatio_tendsto
    planeTopQuadraticEllCoeff_sub_two_linearRatio_eq_incrementIntegral

end TiltedIsing.Impl.Reference.GMT17Native
