-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTransportSlopes
public import TiltedIsing.Impl.Ergodic.BoundedBirkhoffInputHolds

import Mathlib.Tactic

/-!
# Unconditional Palm slope identities

The transport calculation for the physical Palm reference height uses the bounded-Birkhoff
input only through the proper-lift theorem. The input has an internal proof, so the source mean
slope clause is unconditional (the proof of Lemma 6.15 [`lem:physical-reconstruction`]; §6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory

/-- The physical Palm reference-height increments are integrable and have the source mean slope.
This is `E ∇ᵢ φ = -θᵢ` in the density normalization of `physicalPalmExpectedSlope`, with the
bounded-Birkhoff premise discharged by `boundedBirkhoffInput_holds` (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physical_reconstruction_transport_slopes_unconditional
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    Integrable (fun M => physicalPalmSlopeIncrement M i)
      (L.measure.restrict physicalPalmSection) ∧
      physicalPalmExpectedSlope L i =
        -(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2) := by
  exact physical_reconstruction_transport_slopes L boundedBirkhoffInput_holds i

/-! ### Statement — Palm mean slopes used by the proof of Proposition 6.6 [`prop:physical-height-transfer`]

Lean statement, verbatim:

```lean
theorem physical_reconstruction_transport_slopes_unconditional
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    Integrable (fun M => physicalPalmSlopeIncrement M i)
      (L.measure.restrict physicalPalmSection) ∧
      physicalPalmExpectedSlope L i =
        -(lozengeOrientationDensity L (physicalSlopeNormal i) /
          lozengeOrientationDensity L 2)
```

- Stationary diagonal law and its densities: `L`.
- Horizontal direction: `i : Fin 2`.
- Palm reference-height increment: `physicalPalmSlopeIncrement M i`.
- Palm conditioning and normalization by the horizontal-face mass: `physicalPalmSection` and
  `physicalPalmExpectedSlope`.
- Source mean slope `E ∇ᵢ φ = -θᵢ`: the second conjunct.
- The frozen Birkhoff input is not a premise; the proof uses its compiled internal proof
  `boundedBirkhoffInput_holds`.
- Source: the proof of Lemma 6.15 [`lem:physical-reconstruction`]; used in the centering step at §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
