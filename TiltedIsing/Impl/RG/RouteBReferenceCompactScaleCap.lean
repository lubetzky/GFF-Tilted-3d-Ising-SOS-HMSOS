-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonal

/-! # Scale cap for the compact Route B reference -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The all-order compact reference and its restored singleton use this
positive scale cap on the selected member. -/
@[expose] noncomputable def packet8RouteBReferenceCompactScaleCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) : P188.Pos :=
  let h := routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    support.val support.property hPrinted
  ⟨h.choose, h.choose_spec.1⟩

end TiltedIsing.Impl.RG.Weak51
