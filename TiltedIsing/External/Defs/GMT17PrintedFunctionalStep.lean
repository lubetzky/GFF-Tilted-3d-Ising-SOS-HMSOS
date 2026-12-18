-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TiltedIsing.External.Defs.GMT17PrintedAction
public import TiltedIsing.External.Defs.GMT17PrintedDressingDefined
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalTreeValue
public import TiltedIsing.External.Defs.GMT17PrintedGN
public import TiltedIsing.External.Defs.GMT17PrintedShellHistory

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

namespace Functional

/-- The successor of (6.52), pp. 53–54, is the sum (6.57), p. 58,
over whole tested trees. The dressing guard is (6.43)–(6.45),
pp. 52–53. The normalization guard is part of the trajectory below. -/
def Step (a : ℝ) (j : ℕ) (s : ShellHistory j) (U : Action (j + 1)) : Prop :=
  (∀ i : Fin (j + 1), dressingDefined i.val (s i).2) ∧
    ∀ d q, HasSum (fun τ : GN j d => treeValue a j s d τ q) (U d q)

end Functional
end TiltedIsing.Impl.Reference.GMT17Printed
