-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Trace
public import TiltedIsing.Impl.V2.Normalization
public import TiltedIsing.Impl.V2.AffineCovariance
public import TiltedIsing.Impl.V2.AffineTightness
public import TiltedIsing.Impl.V2.WitnessPackage

/-! # Theorem 5.1 in full from the GMT17 input

`CoefficientRgTheoremV2_1` (all of `thm:coefficient-rg` and
`cor:height-covariance-limit`) follows from the five packages; only the
Trace and Witness packages use the GMT17 input (GMT17 Proposition 10), which stays
an explicit hypothesis. -/

public section

namespace TiltedIsing.V2

/-- Theorem 5.1 in full, conditional on the GMT17 input (GMT17 Proposition 10). -/
theorem coefficientRgTheoremV2_1_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    CoefficientRgTheoremV2_1 :=
  coefficientRgTheoremV2_1_of_packages
    (tracePackageV2_1_of_GMT17Proposition10Input h12)
    normalizationPackageV2_1
    affineCovariancePackageV2_1
    affineTightnessPackageV2_1
    (witnessPackageV2_1_of_GMT17Proposition10Input h12)

end TiltedIsing.V2
