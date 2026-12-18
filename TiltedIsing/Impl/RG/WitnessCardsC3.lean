-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessCards
public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSectorC3
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann
open Filter Topology
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- Premise alias using the C.3 tuning statement. -/
def Packet6FixedZeroTuningPremiseC3 (F : Family) : Prop :=
  TiltedIsing.Impl.RG.CoefficientRgFixedZeroTuningStatementC3 F.D

/-- Premise alias using the C.3 central-sector statement,
including its post-temperature size threshold. -/
def Packet6InteractingCentralSectorPremiseC3 (F : Family) : Prop :=
  TiltedIsing.Impl.RG.CoefficientRgInteractingCentralSectorStatementC3 F.D

/-- Conditional assembly with the C.3 tuning and central-sector
statements. The one-insertion and canonical normalization inputs retain the unchanged statements. -/
def Packet6WitnessTailConditionalAssemblyC3 (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K →
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
      (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
        Packet6OneInsertionRgPremise F K Dsp Δ
          (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
        Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) →
    Packet6FixedZeroTuningPremiseC3 F →
      Packet6InteractingCentralSectorPremiseC3 F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

end

end TiltedIsing.Impl.RG.Weak51

end
