-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiCommonLift
public import TiltedIsing.Impl.Transfer.HmsosPalmReferenceHeightIntegrable

import Mathlib.Tactic

/-! # The finite-dimensional physical height transfer

This module proves `HmsosPhysicalHeightTransferFidiStatement`, the finite-test form of
Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`]). The reference-height
clause is `hmsosPhysicalReferenceHasGFFScalingLimit`; the common-lift clause is
`hmsosCommonLift_hasGFFScalingLimit_of_reference`, whose integrability input is
`hmsosPalmReferenceHeight_integrable`. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory

noncomputable section

/-- ** transfer target.** Both finite-dimensional clauses of Proposition 6.6 [`prop:physical-height-transfer`]:
the actual Palm reference height and every common-lift height with stationary ergodic
square-integrable displacement have the stated Gaussian scaling limit. -/
theorem hmsosPhysicalHeightTransferFidi : HmsosPhysicalHeightTransferFidiStatement := by
  intro L hMix hvar μd μφ hμd hμφ _hslopes σd Ld A hA hdiag
  have href := hmsosPhysicalReferenceHasGFFScalingLimit L hMix hvar μd μφ hμd hμφ σd Ld A hA
    hdiag
  refine ⟨href, ?_⟩
  intro Q hfst hstat hsq
  refine hmsosCommonLift_hasGFFScalingLimit_of_reference μφ _ _ href ?_ Q hfst hstat hsq
  intro z
  rw [hμφ]
  exact hmsosPalmReferenceHeight_integrable L z

/-!
## Statement — hmsosPhysicalHeightTransferFidi ( transfer target; unconditional)

Lean statement, verbatim:

```lean
theorem hmsosPhysicalHeightTransferFidi: HmsosPhysicalHeightTransferFidiStatement
```

where `HmsosPhysicalHeightTransferFidiStatement` is the closed `Prop` defined in
`Transfer/HmsosGffPhysicalTransferStatement.lean` (its own statement is there). This theorem
adds no hypothesis to that statement: it proves the `Prop` as defined. Its binders differ from the
hypotheses of Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`]) as follows: the
mixing hypothesis `HmsosMixingLozengeLaw` is added; the moment hypothesis is replaced by the
expanded Lean condition `HmsosDiagonalHeightSecondMoment`; the mean gradients are assumed only at
the origin, whereas Proposition 6.6 assumes them at every `z`; and the diagonal input is the
finite-test GFF limit `TiltedIsing.HasGFFScalingLimit μd σd Ld`, whereas Proposition 6.6 transfers
an arbitrary limit `Y` in local H⁻ˢ modulo constants. The displacement hypotheses are those of
Proposition 6.6. The conclusions are finite-test GFF limits; the almost sure comparison
eq. (6.6) [`eq:reference-coordinate-change`] is not part of the statement.

* First conjunct (reference height): `hmsosPhysicalReferenceHasGFFScalingLimit`
 (`Transfer/HmsosPhysicalHeightTransferFidiProof.lean`).
* Second conjunct (common-lift height): `hmsosCommonLift_hasGFFScalingLimit_of_reference`
 (`Transfer/HmsosPhysicalHeightTransferFidiCommonLift.lean`), applied to the first conjunct and
 to `hmsosPalmReferenceHeight_integrable` (`Transfer/HmsosPalmReferenceHeightIntegrable.lean`).
 The binder of the `Prop` stating the mean slopes of the reference height is not used by this
 proof (the mean slopes are re-derived inside `hmsosPalmReferenceHeight_integrable`).
* Diagonal binder: `TiltedIsing.HasGFFScalingLimit μd σd Ld`, joint convergence on each finite family
 of smooth compactly supported integral-zero tests; it is the first component of
 `HmsosHasLocalSobolevGffLimit μd σd Ld 1`.
* Remaining premises: none beyond the binders of the `Prop`. The Sobolev form
 `HmsosPhysicalHeightTransferStatement`, a helper with weaker thresholds than
 Proposition 6.6 [`prop:physical-height-transfer`], is not proved here; the local `H⁻ˢ` conclusions for every
 `s > 0` are `HmsosPhysicalHeightTransferLocalStatement`, proved as `hmsosPhysicalHeightTransferLocal`.
-/

end
end TiltedIsing.Impl.Transfer

end
