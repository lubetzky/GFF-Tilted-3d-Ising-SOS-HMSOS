-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativeLeg
public import TiltedIsing.External.Defs.GMT17NativePlaneFieldAt
public import TiltedIsing.External.Defs.GMT17PrintedQuadraticRemainderWord
public import TiltedIsing.External.Defs.GMT17PrintedQuarticRemainderWords
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The zero-source P₀ remainder on a point word, (6.10)–(6.11), p. 48,
and (6.55), p. 56. The kernel weight stays at the original positions. -/
noncomputable def remainderAt :
    (d : ℕ) → ℂ → (Fin (2 * (d + 1)) → Leg) → TreeWords
  | 0, c, w => [⟨0, ⟨c, quadraticRemainderWord w⟩⟩]
  | 1, c, w => List.ofFn fun i : Fin 3 => ⟨1, ⟨c, quarticRemainderWords w i⟩⟩
  | d + 2, c, w => [⟨d + 2, ⟨c, fun i => planeFieldAt (w i)⟩⟩]

end TiltedIsing.Impl.Reference.GMT17Printed
