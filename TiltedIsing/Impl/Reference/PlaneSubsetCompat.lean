-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickTerm
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import Mathlib.Tactic

/-! # The occurrence family of a retained subset is compatible with its slot enumeration

Step (b2), piece 5: the vertex of the `i`-th black (white) endpoint in the slot enumeration `pick`
of `NativePositionRetainedSubset` is the black (white) vertex of its occurrence family, which is the
compatibility hypothesis of `planeWickTerm_centerIntegral_eq_routed`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}

theorem NativePositionRetainedSubset.pick_black_vertex (K : NativePositionRetainedSubset f β)
    (i : Fin K.pairs) : (K.pick (.inl i)).1 = K.occurrences.blackVertex i := rfl

theorem NativePositionRetainedSubset.pick_white_vertex (K : NativePositionRetainedSubset f β)
    (i : Fin K.pairs) : (K.pick (.inr (.inl i))).1 = K.occurrences.whiteVertex i := rfl

end TiltedIsing.Impl.Reference.Packet7R1
