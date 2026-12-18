-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedMonomial
public import TiltedIsing.External.Defs.GMT17PrintedMomentum
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords
public import TiltedIsing.External.Defs.GMT17PrintedWordSymbol

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Take the indicated external degree of the finite polynomial in
(6.64)–(6.65), p. 61. The determinant also tests the surviving
differentiated fields. -/
noncomputable def TreeWords.symbol (P : TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ := by
  classical
  exact (P.map fun M =>
    if h : M.1 = d then M.2.weight * wordSymbol (h ▸ M.2.field) c k else 0).sum

end TiltedIsing.Impl.Reference.GMT17Printed
