-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import TiltedIsing.Impl.V2.FlatIsingTv
import TiltedIsing.Impl.V2.Theorem1FromGMT17

/-! # Uniform Ising GFF limit from GMT17 Proposition 10 -/

public section

namespace TiltedIsing.V2

/-- The uniform flat-wall comparison for the erased Ising height law. -/
theorem uniformFlatIsingComparison : UniformFlatIsingComparisonStatement :=
  uniformFlatIsingComparison_of_tv
    (flatIsingTv_of_pinning_and_mass oneSheet_pinning flatIsingExceptionalMass)

/-- The uniform Ising GFF limit from the GMT17 input. -/
theorem isingCase_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    ColdUniform IsingCase :=
  ising_gff_limits_of_GMT17Proposition10Input h12 uniformFlatIsingComparison

end TiltedIsing.V2

end
