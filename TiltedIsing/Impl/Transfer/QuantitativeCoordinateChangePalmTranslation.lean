-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChange
public import TiltedIsing.Impl.Transfer.LiftSublinearGrowth

import Mathlib.Tactic

/-!
# Diagonal height cocycle under integer translations

This is the exact algebraic step preceding the translation estimate in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge

/-- The centered lift `g` has the canonical integer-translation cocycle. The additive change
is exactly `g(z)`, so it disappears when paired with a test of integral zero
(§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem quantitativeCoordinateChangeG_liftShift
    (L : StationaryErgodicLozengeLaw) (M : Dimers.PlaneHoneycombMatching)
    (t : DiagonalPoint) (z : HexCoord) :
    quantitativeCoordinateChangeG L (liftShift z M) t =
      quantitativeCoordinateChangeG L M (t + diagonalPointOfHexCoord z) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z) := by
  rw [quantitativeCoordinateChangeG, liftShift, diagonalLiftHeight_translate]
  rw [quantitativeCoordinateChangeG, quantitativeCoordinateChangeG,
    diagonalLiftHeight_integer]
  simp only [diagonalPointOfHexCoord, Prod.fst_add, Prod.snd_add]
  ring

/-! ### Statement — translation cocycle for the proof of Proposition 6.6 [`prop:physical-height-transfer`]

`quantitativeCoordinateChangeG_liftShift` states, verbatim:

```lean
theorem quantitativeCoordinateChangeG_liftShift
    (L : StationaryErgodicLozengeLaw) (M : Dimers.PlaneHoneycombMatching)
    (t : DiagonalPoint) (z : HexCoord) :
    quantitativeCoordinateChangeG L (liftShift z M) t =
      quantitativeCoordinateChangeG L M (t + diagonalPointOfHexCoord z) -
        quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord z)
```

- Stationary law and matching: `L` and `M`.
- Diagonal point and fixed lattice translation: `t` and `z`.
- Shifted canonical matching: `liftShift z M`.
- The two height evaluations and the additive cocycle: the right-hand side.
- The constant cocycle term is the centered height `g(z)`, which vanishes after pairing with
  a zero-integral test; the quantitative L² estimate is a separate helper step.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
