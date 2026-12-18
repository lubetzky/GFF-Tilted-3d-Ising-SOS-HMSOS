-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingTop
public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesCount
import TiltedIsing.Impl.Transfer.InteractingWitnessTailNodes
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import Mathlib.Tactic

/-! # The canonical witness count from the diagonal-torus bundle 

Copies of `packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnSlopes` and
`packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopes` for
`Packet6MovingCardsAtWitnessOnSlopesDiag`, whose canonical normalization bound is restricted to `ξ ∈ F.K` and tori with
diagonal period lattice (the only ones the count uses). -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- On the matched moving first step: for one common `c, d, fast, z, Δ`, the witness `Qm`
of `GeneralFamilyMovingWitnessAt` (at its exponent `a`) is fed into the one-insertion bound on the matched
moving carrier, its scalar is rewritten to `witnessInsertionBerezin`, and the four-character
sum is divided by the canonical partition sum (the canonical normalization bound restricted to `ξ ∈ F.K` and diagonal tori, with `Dsp` identified by `hDsp` with the matched
moving dispersion on `F.K`). -/
theorem packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnDiag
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
    (hNorm : Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal F K Dsp Δ) :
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
  have hden := hNnorm ξ hx T hT hNnormT ⟨n, Θ₁, Θ₂, hL⟩ w hw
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

/-- The canonical witness count on `F.K` from the bundle
`Packet6MovingCardsAtWitnessOnSlopesDiag`: the shared exponent `a`, the constants `C, rate`, the statement
at `(a, c)` and the witness contract are unpacked and passed to
`packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnDiag`. -/
theorem packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopesDiag
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hparity : HoneycombTorusParitySignInput)
    (hCards : Packet6MovingCardsAtWitnessOnSlopesDiag F m K) :
    Packet6CanonicalWitnessCountOnSlopes F m K := by
  obtain ⟨c, hc, hdata⟩ := hCards
  obtain ⟨cap, hcap⟩ : ∃ cap : ℝ, 0 < cap := ⟨1, one_pos⟩
  obtain ⟨d, hd, -, s₀, fast, z, Dsp, Δ, -, -, -, hDsp, hNorm, a, C, rate, -, hC,
    hrate, hOne, hWit⟩ := hdata cap hcap
  exact packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnDiag
    F m K c d hc hd fast z Dsp Δ hDsp a C rate hC hrate hparity hWit hOne hNorm

end

end TiltedIsing.Impl.RG.Weak51

