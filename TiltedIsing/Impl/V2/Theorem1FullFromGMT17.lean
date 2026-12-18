-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import TiltedIsing.Impl.V2.FlatInterfaceCutoffUniform
import TiltedIsing.Impl.V2.Theorem1IsingFromGMT17
import TiltedIsing.Impl.V2.Theorem1FromGMT17

/-! # Theorem 1 from GMT17 Proposition 10

The four cases of Theorem 1 (`thm:gff-limits`) with one cold threshold,
from the GMT17 input alone: the two flat-wall comparisons are discharged by
`uniformFlatInterfaceCutoff` and `uniformFlatIsingComparison`. The statement of
`gff_limits_v2_of_GMT17Proposition10Input` asserts the four cases under one cold threshold
(`ColdUniform`), with the input as its only hypothesis; the headline form of Theorem 1
[`thm:gff-limits`] is `gffLimitsV2_2_of_GMT17Proposition10Input`. -/

public section

namespace TiltedIsing.V2

/-- The uniform Interface GFF limit from the GMT17 input. -/
theorem interfaceCase_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    ColdUniform InterfaceCase :=
  interface_gff_limits_of_GMT17Proposition10Input h12 uniformFlatInterfaceCutoff

/-- Theorem 1: one cold threshold for all four models, from the GMT17 input. -/
theorem gff_limits_v2_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    ColdUniform (fun β θ₁ θ₂ ↦
      HmsosCase β θ₁ θ₂ ∧ SosCase β θ₁ θ₂ ∧ InterfaceCase β θ₁ θ₂ ∧ IsingCase β θ₁ θ₂) :=
  gff_limits_of_GMT17Proposition10Input h12 uniformFlatInterfaceCutoff
    uniformFlatIsingComparison

end TiltedIsing.V2

end
