-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired

/-! # Terminal shell analyticity at large periods -/

public section

open Filter
open TiltedIsing.Impl.Reference
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

/-- Terminal shell analyticity for each fixed shell and Schwartz source list. -/
@[expose] def Packet9TerminalShellAnalyticEventual (D : AdaptedInfraredCutoffData) (g₀ : ℝ) : Prop :=
  ∀ g : ℝ, |g| < g₀ → ∀ (m : ℕ) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
    3 ≤ m → ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
      AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0

end TiltedIsing.Impl.RG.Weak51
