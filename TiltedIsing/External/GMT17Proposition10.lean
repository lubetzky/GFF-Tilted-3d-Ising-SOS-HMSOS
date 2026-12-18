-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalHasPrintedTrajectory

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Topology

/-- The quartic conclusion of GMT17 Proposition 10, (6.77)–(6.78),
pp. 65–66, on its printed trajectory. The parameter is the plaquette
coupling of (6.50), p. 54. The uniform error uses (h=-j) in (6.78).
External input. -/
def GMT17Proposition10Input : Prop :=
  ∃ (r C θ : ℝ) (F : ℝ → ℝ) (w : ℝ → ℕ → ℝ),
    0 < r ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    AnalyticOnNhd ℝ F (Set.Ioo (-r) r) ∧
    ∀ a : ℝ, |a| < r →
      Functional.HasPrintedTrajectory a (w a) ∧
      w a 0 = -32 * (Real.exp a - 1) ∧
      Tendsto (w a) atTop (𝓝 (F a)) ∧
      ∀ j : ℕ, |w a j - F a| ≤ C * a^2 * (2 : ℝ)^(-θ * (j : ℝ))

end TiltedIsing.Impl.Reference.GMT17Printed
