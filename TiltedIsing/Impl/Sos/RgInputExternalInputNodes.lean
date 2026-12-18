-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.External.WeightedBulkLocalStatistics
public import TiltedIsing.Impl.Sos.RgInputNode
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! Conditional source nodes for Theorem 4.7 [`thm:history-rg-input`], §4 [`sec:model-grassmann`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Dimers

/-- `thm:history-rg-input#verify-input` with the honeycomb-parity and weighted-bulk inputs. -/
theorem sosRgInput_verifyInput_of_externalInputs
    (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgVerifiedClauses hInput := by
  exact sosRgInput_verifyInput_of_mixedEnvelopes
    sosMixedEnvelopes_statement_node hInput hbulk

/-- Parent Theorem 4.7 [`thm:history-rg-input`] with the honeycomb-parity and weighted-bulk inputs. -/
theorem sosRgInput_of_externalInputs
    (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgInputConclusion hInput := by
  exact sosRgInput_of_mixedEnvelopes
    sosMixedEnvelopes_statement_node hInput hbulk

end TiltedIsing.Impl.Sos
end

/-!
## Statements

### `sosRgInput_verifyInput_of_externalInputs`

```lean
theorem sosRgInput_verifyInput_of_externalInputs
    (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgVerifiedClauses hInput
```

* `hInput`: the honeycomb-parity input, used by the fixed-sector clause.
* `hbulk`: the frozen weighted-bulk input, used by the free weighted bulk identity.
* `completion`, `sector`, and `bulkWindow`: the canonical completion, sector projection, and finite-window identities with their native eventual-temperature and volume quantifiers.
* `marked`: the source marked-family bounds, including the source collection quantifiers.
* `exceptions`, `smallAgreement`, and `coefficientSources`: the non-small size bound, bulk agreement, and complete Grassmann/source property record.
* The mixed-envelope premise required by the conditional helper is supplied by `sosMixedEnvelopes_statement_node`, so the only hypotheses on this node are the honeycomb-parity and weighted-bulk inputs.

### `sosRgInput_of_externalInputs`

```lean
theorem sosRgInput_of_externalInputs
    (hInput : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) : SosRgInputConclusion hInput
```

* `hInput` and `hbulk`: exactly the honeycomb-parity and weighted-bulk input propositions.
* `coefficientSourceMarked`: coefficient, source, fixed-sector, bulk-window, and marked verifications for the native SOS coefficients.
* `mixed`: the proved mixed-envelope source result.
* `fiberPressure`, `physicalLaw`, and `historyFiber`: exact two-step partition pressure, rooted physical law, cutoff removal, and history-sum identity.
* `literalLocality` and `planarTranslation`: the source coefficient comparison and common planar translation identities.
* `scalesAvailable`: all large periods admit the actual coefficient scales in the source regime.
* Each structure field retains its own original quantifier order and constant scope.
* The single-helper assembly compiles after supplying only `SosMixedEnvelopesStatement` and these two inputs, so the previously unwritten verification bridge at is formally filled.
-/
