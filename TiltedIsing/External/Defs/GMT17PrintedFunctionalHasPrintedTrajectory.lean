-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17PrintedAction
public import TiltedIsing.External.Defs.GMT17PrintedBare
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalStep
public import TiltedIsing.External.Defs.GMT17PrintedJets

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

namespace Functional

/-- The zero-source P₀ trajectory of (6.50)–(6.53), pp. 53–54.
The jets are those of (6.17), (6.21), (6.33), pp. 49–51. The
normalization and quartic readout use (6.40), (6.49), pp. 52–54. -/
def HasPrintedTrajectory (a : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (V : (j : ℕ) → Action j) (ell z : ℕ → ℝ),
    V 0 = bare a ∧
    ∀ j, Jets j (V j) (ell j) (z j) ∧
      1 + z j ≠ 0 ∧ w j = ell j / (1 + z j)^2 ∧
      Step a j (fun i => (w i.val, z i.val)) (V (j + 1))

end Functional
end TiltedIsing.Impl.Reference.GMT17Printed
