-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingMatched
public import TiltedIsing.Impl.RG.WitnessMovingNormSeed
public import TiltedIsing.Impl.RG.WitnessMovingTopLocalized
public import TiltedIsing.Impl.RG.WitnessMovingTopRows
public import TiltedIsing.Impl.RG.GeneralFamilyPressureCutoff
public import TiltedIsing.Impl.Transfer.HmsosSampledCompactSelection
public import TiltedIsing.Impl.Transfer.HmsosSampledUniformShellBudget
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import Mathlib.Tactic

/-! # The top assembly of the producer route, conditional on the matching hypothesis

`packet6_movingCardsAtWitnessDiag_of_matchedMembers`: PROVEN UNDER FURTHER ASSUMPTIONS. The only
hypothesis beyond the external inputs is the matching hypothesis `Packet6MatchedMembersOnSlopes`, quantified over the small first steps. The conclusion is the
bundle `Packet6MovingCardsAtWitnessOnSlopes` with its canonical normalization conjunct replaced by the restricted premise
`Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal` (slopes in `F.K`, tori with diagonal period
lattice): the literal canonical normalization bound (`WitnessCards.lean`) quantifies over every slope of the slice
parameter range and every torus of `F.D.slice beta`, for which neither realized members (slopes outside
`F.K`) nor the four-character reconstruction (tori without diagonal lattice) are available. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The part of the canonical normalization bound (`Packet6CanonicalNormalizationLowerBoundPremise`) used by the canonical witness
count: slopes in `F.K` and tori whose period lattice is diagonal. -/
def Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal (F : Family)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily (ℝ × ℝ))
    (Δ : RgBulkScalarFamily (ℝ × ℝ)) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop,
    let D := F.D.slice β
    ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          (∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) → ∀ w ∈ K,
            c₂ * rgDeletedDeterminantNormalization T
                (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights) ≤
              ∑' P : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                  w.toLiquidHoneycombWeights P

/-- `Packet6MovingCardsAtWitnessOnSlopes` with the canonical normalization bound replaced by the restricted premise. -/
def Packet6MovingCardsAtWitnessOnSlopesDiag (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) : Prop :=
  ∃ (c : ℝ) (hc : 0 < c), ∀ cap : ℝ, 0 < cap →
    ∃ (d : ℝ) (hd : 0 < d), d ≤ cap ∧
      ∃ (s₀ : {s : ℝ // 0 < s}) (fast : K → DressedDispersionSourceFastFamily)
        (z : ℝ → F.K → (w : K) → DressedSourceParameter (fast w).s₀.val (fast w).bStar)
        (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
        (∀ w, (fast w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) ∧
        (∀ w, (fast w).s₀ = s₀) ∧
        (∀ w, firstStepFamilyMovingSupportConstant (fast w).source * s₀.val ≤ d) ∧
        (∀ (β : ℝ) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : K),
          Dsp β ξ w.val.toLiquidHoneycombWeights =
            rgDressedFourierDispersion (sourceFastSetup (fast w) (z β ⟨ξ, hξ⟩ w))) ∧
        let cut (w : K) :=
          generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights
        Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal F K Dsp Δ ∧
          ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
            Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K fast cut z Δ a c ∧
            ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
              ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
                ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
                  (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
                  GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT
                    w.val.toLiquidHoneycombWeights (cut w) (fast w) a c C rate

end

end TiltedIsing.Impl.RG.Weak51

