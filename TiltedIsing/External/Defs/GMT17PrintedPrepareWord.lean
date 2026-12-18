-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedMonomial
public import TiltedIsing.External.Defs.GMT17PrintedRemainderAt
public import TiltedIsing.External.Defs.GMT17PrintedRescaleEven
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The linear remainder on an inherited word, (6.58), p. 58,
followed by the field rescaling of (6.46), p. 53. Only the two
localized degrees require resolving the finite supports of inherited fields. -/
noncomputable def prepareWord (z : ℝ) :
    (D : Σ d : ℕ, PlaneGroupedMonomial d) → TreeWords
  | ⟨0, M⟩ => by
    classical
    exact (Fintype.piFinset fun i => (M.field i).support).toList.flatMap fun w =>
      remainderAt 0 (rescaleEven z 0 * M.weight * ∏ i, M.field i (w i)) w
  | ⟨1, M⟩ => by
    classical
    exact (Fintype.piFinset fun i => (M.field i).support).toList.flatMap fun w =>
      remainderAt 1 (rescaleEven z 1 * M.weight * ∏ i, M.field i (w i)) w
  | ⟨d + 2, M⟩ => [⟨d + 2, ⟨rescaleEven z (d + 2) * M.weight, M.field⟩⟩]

end TiltedIsing.Impl.Reference.GMT17Printed
