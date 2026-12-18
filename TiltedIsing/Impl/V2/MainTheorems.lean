-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocReduction
public import TiltedIsing.Impl.V2.HsLocTestDensity
public import TiltedIsing.Impl.V2.HsLocLocalBound
public import TiltedIsing.Impl.V2.HsLocTorusBound
public import TiltedIsing.Impl.V2.HsLocIdentification
public import TiltedIsing.Impl.V2.HsLocTransfer

/-!
# The standard local Sobolev space and the main theorems in its topology

`sobolevPackageV2_2` is the unconditional identification of `HsLoc s` (the standard
`H^{-s}_loc(ℝ²)`, defined from Mathlib's distributions and Bessel-potential spaces) with the
window-coordinate carrier `LocalField s χ`, with pairings and pinning (`HsLocTheorem`), for every
`s > 0`. The three theorems below state Theorems 1, 2 and 5.1 (with the height covariance
corollary and the affine interpolation) with every `H^{-s}_loc` clause in both topologies, from
the GMT17 input alone.
-/

@[expose] public section

namespace TiltedIsing.V2

/-- The standard `H^{-s}_loc(ℝ²)` is identified with `LocalField s χ` for every `s > 0` and every
admissible window family `χ` (unconditional). -/
theorem sobolevPackageV2_2 : SobolevPackageV2_2 :=
  sobolevPackageV2_2_of_interfaces hsLocS1Interface hsLocS2Interface hsLocS3Interface

/-- Theorem 1: the four models, with the GFF limit in the window carrier and in the
standard `H^{-s}_loc`, from the GMT17 input. -/
theorem gffLimitsV2_2_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) : GffLimitsV2_2 :=
  gffLimitsV2_2_of_packages h12 sobolevPackageV2_2 gffTransferPackageV2_2

/-- Theorem 2, from the GMT17 input. -/
theorem rgTypicalV2_2_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) : RgTypicalV2_2 :=
  rgTypicalV2_2_of_packages h12 sobolevPackageV2_2 gffTransferPackageV2_2

/-- Theorem 5.1 in full with the height covariance corollary, from the GMT17 input. -/
theorem coefficientRgTheoremV2_2_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    CoefficientRgTheoremV2_2 :=
  coefficientRgTheoremV2_2_of_packages h12 sobolevPackageV2_2 gffTransferPackageV2_2
    cellTightnessPackageV2_2 affineTightnessTransferPackageV2_2

end TiltedIsing.V2
