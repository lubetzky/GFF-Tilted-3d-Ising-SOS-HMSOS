-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.Impl.Dimers.Input3Dlr

/-!
# Existence of the free liquid plane Gibbs law

For every liquid weight the weak subsequential limits of the free square-torus laws
(`exists_subseq_tendsto_probabilityMeasure`) form a nonempty set of probability measures on plane
matchings. By `exists_tendsto_freeSquareTorusMeasure_cylinder` every cylinder probability converges
along the full sequence of sides, so each such limit is a full-sequence local limit
(`isFreeTorusLocalLimit_of_tendsto`). A limit is translation invariant
(`isTranslationInvariant_of_tendsto`) and satisfies the finite-region DLR condition
(`isDimerGibbsMeasure_of_tendsto`), the latter by passing the finite DLR identity of the torus law
(`torus_dlr_identity`) to the limit and extending it from exterior cylinders to all invariant
measurable events with `ext_of_generate_finite`.

The statement is Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005),
Theorem 2.1, which they attribute to Sheffield, Random surfaces, 2005 (arXiv:math/0304049). The
proof here does not follow Sheffield: the cylinder limits come from the determinantal route of
`Input3Step5`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

/-- For every liquid weight there is a probability measure on plane matchings that is
a full-sequence local limit of the free square-torus laws, a dimer Gibbs measure and translation
invariant. -/
theorem freeLiquidLawExistenceInput_holds : FreeLiquidLawExistenceInput :=
  fun w => exists_freeLiquid_measure w

end TiltedIsing.Impl.Dimers

end
