-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesCards
public import TiltedIsing.Impl.RG.WitnessCardsOnSlopes
public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMovingWitness
import TiltedIsing.Impl.Transfer.InteractingWitnessTailNodes
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import Mathlib.Tactic

/-! # Canonical witness count from the matched moving first step -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The common data for the weights `K`: for every cap on the exterior radius `d`
(the cap is the one of `generalFamilyIndexedMovingWitness_of_externalInputs`) there are a radius
`d ≤ cap`, a common scale `s₀`, the moving family `fast` with the chart, common-scale and support
hypotheses of that producer, the matched members `z`, and the scalar `Δ`, such that the one-insertion bound on the matched
moving first step (for `cut w := generalFamilyPressureCutoff c d hc hd w`) holds, and the canonical normalization bound holds for a
dispersion family `Dsp` that equals the matched moving dispersion
`rgDressedFourierDispersion (sourceFastSetup (fast w) (z β ξ w))` at the slopes `ξ ∈ F.K` and the
weights of `K` (the instantiation; `Dsp` is unconstrained at `ξ ∉ F.K`, where
`z β ξ w` is undefined). -/
def Packet6MovingCardsOnSlopes (F : Family) (K : Set NormalizedLiquidWeight) : Prop :=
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
        Packet6OneInsertionMovingRgPremiseOnSlopes F K fast
          (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) z Δ c ∧
        Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ

/-- On the matched moving first step: for one common `c, d, fast, z, Δ`, the witness `Qm`
of `GeneralFamilyMovingWitnessAt` (at its exponent `a`) is fed into the one-insertion bound on the matched
moving carrier, its scalar is rewritten to `witnessInsertionBerezin`, and the four-character
sum is divided by the canonical partition sum (the canonical normalization bound, with `Dsp` identified by `hDsp` with the matched
moving dispersion on `F.K`). -/
theorem packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnSlopes
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (fast : K → DressedDispersionSourceFastFamily)
    (z : ℝ → F.K → (w : K) → DressedSourceParameter (fast w).s₀.val (fast w).bStar)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (hDsp : ∀ (β : ℝ) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : K),
      Dsp β ξ w.val.toLiquidHoneycombWeights =
        rgDressedFourierDispersion (sourceFastSetup (fast w) (z β ⟨ξ, hξ⟩ w)))
    (a C rate : ℝ) (hC : 0 < C) (hrate : 0 < rate)
    (hparity : HoneycombTorusParitySignInput)
    (hWit : ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
          GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT
            w.val.toLiquidHoneycombWeights
            (generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
            (fast w) a c C rate)
    (hOne : Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K fast
      (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) z Δ a c)
    (hNorm : Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) :
    Packet6CanonicalWitnessCountOnSlopes F m K := by
  obtain ⟨Cone, hCone, hevOne⟩ := hOne
  obtain ⟨c₂, hc₂, hevNorm⟩ := hNorm
  refine ⟨4 * (Cone * C) / c₂, rate, by positivity, hrate, ?_⟩
  filter_upwards [hWit, hevOne, hevNorm] with β hWitβ hOneβ hNormβ
  dsimp only at hWitβ hOneβ hNormβ
  intro hβ
  obtain ⟨Nwit, hNwit⟩ := hWitβ hβ
  obtain ⟨None, hNone⟩ := hOneβ hβ
  obtain ⟨Nnorm, hNnorm⟩ := hNormβ hβ
  refine ⟨max Nwit (max None Nnorm), ?_⟩
  intro ξ hx n Θ₁ Θ₂ hn T hT hscale hL w hw x s hs
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  have hscaleAll : max Nwit (max None Nnorm) ≤ (T.scale : ℕ) := by
    rw [hscale]
    exact hn
  have hNwitT : Nwit ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans hscaleAll
  have hNoneT : None ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hscaleAll)
  have hNnormT : Nnorm ≤ (T.scale : ℕ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hscaleAll)
  let D := F.D.slice β
  let marked := m.slice β
  have hrec : RgFourCharacterReconstruction T w.toLiquidHoneycombWeights :=
    rgFourCharacterReconstruction_of_diagonal hparity n Θ₁ Θ₂ hL w.toLiquidHoneycombWeights
  obtain ⟨y, coeff, hy, hcoeff, hrec⟩ := hrec
  have hden := hNnorm ξ hξ T hT hNnormT w hw
  have hMpos : 0 < rgDeletedDeterminantNormalization T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights) :=
    rgDeletedDeterminantNormalization_pos T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
  have hbound : ∀ (j : Fin 4) (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (s : ℕ) (hs : 1 ≤ s),
      ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
          w.toLiquidHoneycombWeights (y j)‖ ≤
        Cone * C * Real.exp (-rate * max (s : ℝ) (D.fatSize β)) *
          rgDeletedDeterminantNormalization T
            (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights) := by
    intro j x' s' hs'
    obtain ⟨Qm, hrep, hscalar⟩ := hNwit ξ hξ ⟨w, hw⟩ T hT hNwitT (y j) (hy j)
      (z β ⟨ξ, hx⟩ ⟨w, hw⟩) x' s' hs'
    have hone := hNone ⟨ξ, hx⟩ T hT hNoneT ⟨w, hw⟩ (y j) (hy j) x'
      (C * Real.exp (-rate * max (s' : ℝ) (D.fatSize β))) Qm hrep
    have hweights : (generalFamilyPressureCutoff c d hc hd
        w.toLiquidHoneycombWeights).cutoff.weights = w.toLiquidHoneycombWeights := rfl
    simp only [hweights] at hone
    rw [hscalar] at hone
    rw [hDsp β ξ hx ⟨w, hw⟩]
    simpa [mul_assoc] using hone
  exact canonicalExpectation_le_of_twistData D marked β hβ ξ hξ T hT
    w.toLiquidHoneycombWeights (Cone * C) rate c₂
    (rgDeletedDeterminantNormalization T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)) hc₂ hMpos hden y coeff hcoeff hrec hbound x s hs

/-- The canonical witness count on `F.K` from the one-insertion bound on the matched moving first
step and the canonical normalization bound at one common choice of `d, fast, z, Δ`, the witness being supplied by `generalFamilyIndexedMovingWitness_of_externalInputs`. -/
theorem packet6_canonicalWitnessCount_of_movingFirstIntegration_oneInsertion_normalizationOnSlopes
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (hCards : Packet6MovingCardsOnSlopes F K) :
    Packet6CanonicalWitnessCountOnSlopes F m K := by
  obtain ⟨c, hc, hdata⟩ := hCards
  obtain ⟨cap, hcap, hprod⟩ :=
    generalFamilyIndexedMovingWitness_of_externalInputs F K hK hexistence hparity c hc
  obtain ⟨d, hd, hdcap, s₀, fast, z, Dsp, Δ, hchart, hscale, hsupport, hDsp, hOne, hNorm⟩ :=
    hdata cap hcap
  obtain ⟨a, C, rate, κMax, ρMax, ha, hC, hrate, -, -, -, hev⟩ :=
    hprod d hd hdcap s₀ fast hchart hscale hsupport m
  exact packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnSlopes
    F m K c d hc hd fast z Dsp Δ hDsp a C rate hC hrate hparity hev (hOne a ha) hNorm

end

end TiltedIsing.Impl.RG.Weak51

