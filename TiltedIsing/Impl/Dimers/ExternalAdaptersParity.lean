-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.External.Defs.TorusMatchingPerm

public import TiltedIsing.Impl.Lozenge.TorusHeight

/-!
# Torus permutation and parity input

This small dependency layer is re-exported by `ExternalAdapters`. It is kept separate so the
conditional torus parity algebra can use the canonical external input without importing the RG adapter
layer, whose geometry dependencies themselves include the torus aggregator.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- Compatibility lemma. -/
theorem torusMatching_mate_color {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (v : QuotientHexVertex L) :
    (M.mate v).2 = !v.2 := by
  rcases M.adjacent v with ⟨i, hi⟩
  rw [hi]
  simp [quotientNeighbor]

/-- The permutation sends a black coordinate to the coordinate of its white mate. -/
@[simp] theorem torusMatchingPerm_apply {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (q : HexCoord ⧸ L) :
    torusMatchingPerm M q = (M.mate (q, true)).1 := rfl

/-- The inverse permutation is the black coordinate paired with the white vertex. -/
@[simp] theorem torusMatchingPerm_symm_apply {L : AddSubgroup HexCoord}
    (M : HoneycombTorusMatching L) (q : HexCoord ⧸ L) :
    (torusMatchingPerm M).symm q = (M.mate (q, false)).1 := rfl

end TiltedIsing.Impl.Dimers

end
