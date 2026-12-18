-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Basic.Complex.Basic
public import TiltedIsing.External.Defs.GMT17PrintedGN
public import TiltedIsing.External.Defs.GMT17PrintedLocalQuartic
public import TiltedIsing.External.Defs.GMT17PrintedProbe
public import TiltedIsing.External.Defs.GMT17PrintedShellHistory
public import TiltedIsing.External.Defs.GMT17PrintedShellTreePositions
public import TiltedIsing.External.Defs.GMT17PrintedShellTreeWords
public import TiltedIsing.External.Defs.GMT17PrintedTorusPairing
public import TiltedIsing.External.Defs.GMT17PrintedTreeWordsSymbol

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

namespace Functional

/-- The recursively evaluated tree of (6.58), pp. 58–59, equal by
`Functional.recursiveTreeValue_eq_treeValue` to the placement sum.
The common translation is removed by (6.17), p. 49. The local quartic
is the singleton branch. Guarded placement summability follows from
`treePlacement_summable_at`. -/
noncomputable def treeValue (a : ℝ) :
    (j : ℕ) → ShellHistory j → (d : ℕ) → GN j d →
      Probe (j + 1) (2 * (d + 1)) → ℂ
  | 0, s, d, tree, q =>
    ∑' p : tree.Positions 0, torusPairing q ((tree.words a 0 s 0 p).symbol d q.color)
  | j + 1, s, _, .inl ⟨rfl⟩, q =>
    localQuartic (j + 2) (s (Fin.last _)).1 1 q
  | j + 1, s, d, .inr tree, q =>
    ∑' p : tree.Positions (j + 1),
      torusPairing q ((tree.words a (j + 1) s 0 p).symbol d q.color)

end Functional
end TiltedIsing.Impl.Reference.GMT17Printed
