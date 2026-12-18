-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMarkedBound
public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMarkedMargins
public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertionNode
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
public import TiltedIsing.Impl.Transfer.WitnessFirstStepQuantitativeCutoff

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers
open Filter Topology
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

local instance packet6MatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Statement for the exact overlapping insertion, on the supplied
general-family marked envelope (§5.6 [`sec:interacting-witnesses`]). -/
def Packet6OverlappingWitnessInsertionIdentity (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D) : Prop :=
  ∀ (β : ℝ) (hβ : β ∈ (F.D.slice β).betaRange)
    (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori)
    (θ : F.K)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
      OverlappingWitnessInsertionConclusionEnv (F.D.slice β) (m.slice β) β hβ θ.val
        (coefficientRgSlopeMemSlice F.range θ.property β) T hT x s hs w y

/-- W-2: the supplied-family instance of the overlapping insertion
identity. The slope adapter supplies the slice parameter-range proof. -/
theorem packet6_overlappingWitnessInsertionIdentity (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D) :
    Packet6OverlappingWitnessInsertionIdentity F m := by
  intro β hβ T hT θ x s hs w y
  exact generalFamilyIndexedMarkedInsertion F m β hβ θ T hT x s hs w y

/-- W-3′: the exact general-family first-integration theorem, with its
pressure-selected cutoff family and unit output. -/
theorem packet6_generalFamilyIndexedMarkedFirstIntegration_of_externalInputs
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) :
    IndexedWitnessFirstIntegrationWithUnit F.D m K
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c :=
  generalFamilyIndexedMarkedFirstIntegration_of_externalInputs F m K hK hparity hexistence
    c dcap hc hdcap

/-! `prop:witness-first-integration` is already proved for the supplied
family, with the source's actual cutoff. W-3′ records that exact theorem
type instead of introducing a free cutoff. -/

/-- Family-uniform form of the `OneInsertionRgBound` statement
(`WitnessFirstIntegrationNorm.lean`), for the cutoff selected.
The positive constants and norm parameters are fixed before temperature;
the eventual estimate is uniform over the moving slices of `F`. -/
def Packet6OneInsertionRgBoundPremise (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (a c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    let D := F.D.slice β
    ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ D.parameterRange →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
              (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T
                (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y))),
              HasBalancedSingleInsertionRepresentative
                (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x Q q →
              ‖firstIntegratedInsertionBerezin D β ξ T hT
                  (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y Q‖ ≤
                C * q * rgDeletedDeterminantNormalization T
                  (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights)

/-- The `OneInsertionRgBound` statement for every positive spatial
norm parameter, with the scale `c` and cutoff family fixed once. Each bound
constant is chosen before temperature and is uniform over the family slices. -/
def Packet6OneInsertionRgPremise (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Packet6OneInsertionRgBoundPremise F K Dsp Δ cutOf a c

/-- Family-uniform lower half of `eq:canonical-normalization-bound`
(eq. (5.51) [`eq:canonical-normalization-bound`]), with the same normalization families as the one-insertion bound. Its fixed-slice
statement is exactly the `CanonicalNormalizationLowerBoundPinned`
(`InteractingWitnessTailPinned.lean`); this wrapper makes its constants
uniform over the temperature slices of `F`. -/
def Packet6CanonicalNormalizationLowerBoundPremise (F : Family)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily (ℝ × ℝ))
    (Δ : RgBulkScalarFamily (ℝ × ℝ)) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop,
    let D := F.D.slice β
    ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ D.parameterRange →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) → ∀ w ∈ K,
          c₂ * rgDeletedDeterminantNormalization T
              (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights) ≤
            ∑' P : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                w.toLiquidHoneycombWeights P

/-- Source-premise statement for `prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
def Packet6FixedZeroTuningPremise (F : Family) : Prop :=
  TiltedIsing.Impl.RG.CoefficientRgFixedZeroTuningStatement F.D

/-- Source-premise statement for `prop:interacting-central-sector`
(Proposition 5.42 [`prop:interacting-central-sector`]). -/
def Packet6InteractingCentralSectorPremise (F : Family) : Prop :=
  TiltedIsing.Impl.RG.CoefficientRgInteractingCentralSectorStatement F.D

/-- Conditional assembly statement for the supplied-mark conclusion.
For each compact weight set, the first input packages the separate
one-insertion bound and canonical normalization lower bound. The other
analytic inputs are fixed-zero tuning and central-sector lower bound;
the parity and free-law inputs discharge the theorem.
The standing source inputs `Admissible F` and `F.marks = some m` are fixed
parameters. -/
def Packet6WitnessTailConditionalAssembly (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K →
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
      (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
        Packet6OneInsertionRgPremise F K Dsp Δ
          (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
        Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) →
    Packet6FixedZeroTuningPremise F →
      Packet6InteractingCentralSectorPremise F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

end
end TiltedIsing.Impl.RG.Weak51

end
