-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeExactZeros
public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity

/-! # Transport from the selected moving witness to an exact-zero chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem lastMode_sourceSetupAt_eq_of_data
    {A B : DressedDispersionSourceData}
    {s t : {x : ℝ // 0 < x}} {y z : PhysicalChartParameter}
    (hA : A = B) (hs : s = t) (hy : y = z)
    (hyA : y ∈ physicalParameterChartDomain A.chart.D (A.chart.p 0) (A.chart.simpleZero 0) s)
    (hzB : z ∈ physicalParameterChartDomain B.chart.D (B.chart.p 0) (B.chart.simpleZero 0) t) :
    dressedSourceSetupAt A s y hyA = dressedSourceSetupAt B t z hzB := by
  subst B t z
  rfl

/-- The matched physical setup uses the original symbol, the outer scale
and the moving parameter. Changing the quantitative witness for those
same data preserves the setup, including the physical differential
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sourceFastSetup_eq_exactZero_of_data
    (F : DressedDispersionSourceFastFamily) (E : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (z : DressedSourceParameter E.s₀.val E.bStar)
    (hsource : F.source.toDressedDispersionSourceData = E.source.toDressedDispersionSourceData)
    (hs : F.s₀ = E.s₀) (hy : y.val = z.val) :
    sourceFastSetup F y = E.physicalSetup z := by
  unfold sourceFastSetup DressedDispersionSourceExactZeroFamily.physicalSetup
    dressedDispersionSourceFamilySetup
  exact lastMode_sourceSetupAt_eq_of_data hsource hs hy _ _

/-- The same identification transports the fast rows used by the fixed
moving first-step family. The Fourier integrands are determined by the
physical setup (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sourceFastSpatial_eq_of_setup
    (F E : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (z : DressedSourceParameter E.s₀.val E.bStar)
    (hsetup : sourceFastSetup F y = sourceFastSetup E z)
    (x : ℤ × ℤ) :
    dressedSourceFastSpatialMatrixElement F y x = dressedSourceFastSpatialMatrixElement E z x := by
  simp only [dressedSourceFastSpatialMatrixElement, dressedSourceFastCoefficientIntegrand, hsetup]

end TiltedIsing.Impl.Transfer
