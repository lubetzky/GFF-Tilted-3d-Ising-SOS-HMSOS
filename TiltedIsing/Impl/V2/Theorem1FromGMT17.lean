-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.V2.Theorem1ModelsReduction
import TiltedIsing.Impl.V2.CoefficientRgCoreSpine0ApprovedInputs
import TiltedIsing.Impl.V2.CoefficientRgProjectionOfCore
import TiltedIsing.Impl.V2.DiagonalLocalLimit
import TiltedIsing.Impl.V2.PhysicalLocalLimit
import TiltedIsing.Impl.V2.Theorem1HmsosCoupling
import TiltedIsing.Impl.V2.Theorem1InterfaceCoupling
import TiltedIsing.Impl.V2.Theorem1SelfRoot
import TiltedIsing.Impl.V2.Theorem1SosCoupling
import TiltedIsing.Impl.V2.Theorem1UniformDiagonal

/-! # Conditional Theorem 1 from GMT17 Proposition 10 -/

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl.Transfer

/-- The uniform HMSOS GFF limit from the GMT17 input. -/
theorem hmsos_gff_limits_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    ColdUniform HmsosCase :=
  hmsosCase_of_v2Inputs
    (coefficientRgTheoremV2_of_core (coefficientRgCoreV2_of_GMT17Proposition10Input h12)
      diagonalLocalLimitStatement)
    hmsosPhysicalHeightTransferLocal hmsosUniformDiagonalApplication
    hmsosUniformPhysicalCoupling localGffLimitSelfRoot

/-- The uniform SOS GFF limit from the GMT17 input. -/
theorem sos_gff_limits_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    ColdUniform SosCase :=
  sosCase_of_v2Inputs
    (coefficientRgTheoremV2_of_core (coefficientRgCoreV2_of_GMT17Proposition10Input h12)
      diagonalLocalLimitStatement)
    hmsosPhysicalHeightTransferLocal sosUniformDiagonalApplication
    sosUniformPhysicalCoupling localGffLimitSelfRoot

/-- The uniform Interface GFF limit from the GMT17 input and the flat cutoff comparison. -/
theorem interface_gff_limits_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hcut : UniformFlatInterfaceCutoffStatement) : ColdUniform InterfaceCase :=
  interfaceCase_of_v2Inputs
    (coefficientRgTheoremV2_of_core (coefficientRgCoreV2_of_GMT17Proposition10Input h12)
      diagonalLocalLimitStatement)
    hmsosPhysicalHeightTransferLocal interfaceUniformDiagonalApplication
    interfaceUniformPhysicalCoupling hcut localGffLimitSelfRoot

/-- The uniform Ising GFF limit from the GMT17 input and the erased flat Ising comparison. -/
theorem ising_gff_limits_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hF : UniformFlatIsingComparisonStatement) : ColdUniform IsingCase :=
  isingCase_of_v2Inputs
    (coefficientRgTheoremV2_of_core (coefficientRgCoreV2_of_GMT17Proposition10Input h12)
      diagonalLocalLimitStatement)
    hmsosPhysicalHeightTransferLocal isingUniformDiagonalApplication
    isingUniformPhysicalCoupling hF localGffLimitSelfRoot

/-- One cold threshold for all four GFF limits, conditional on the GMT17 Proposition 10 input
and the two flat-wall comparisons (§1 [`sec:intro`]). -/
theorem gff_limits_of_GMT17Proposition10Input
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hcut : UniformFlatInterfaceCutoffStatement) (hF : UniformFlatIsingComparisonStatement) :
    ColdUniform (fun β θ₁ θ₂ ↦
      HmsosCase β θ₁ θ₂ ∧ SosCase β θ₁ θ₂ ∧ InterfaceCase β θ₁ θ₂ ∧ IsingCase β θ₁ θ₂) :=
  gff_limits_of_v2Cases (hmsos_gff_limits_of_GMT17Proposition10Input h12)
    (sos_gff_limits_of_GMT17Proposition10Input h12)
    (interface_gff_limits_of_GMT17Proposition10Input h12 hcut)
    (ising_gff_limits_of_GMT17Proposition10Input h12 hF)

end TiltedIsing.V2

end
