-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedThinExponential
public import TiltedIsing.Impl.Transfer.WitnessMarkedFatExponential
public import TiltedIsing.Impl.Transfer.WitnessMarkedRateSum

/-! # Combined marked-node exponential rate -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- Conditional marked-node rate with a common thin and fat exponential margin.
The split, charts and Gram vectors are shared by both estimates. -/
theorem witnessMarkedRate_exp_le_of_margins {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (s ε c L u p r a : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
    (hp : marked.epsilonMarked β ≤ p / 16)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), (TorusFirstTreesInputChart.ordinary P).activity cut y
      (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P))
    (hq0 : 0 ≤ D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)))
    (hq : D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a))
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      (mkChart P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ)))
    (hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
      Real.exp (-r + 12 * s + 2 * u) ≤ Real.exp (-2 * a)) :
    (∑' P, (witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
      ordChart mkChart hordDet hmkDet).markPlace s ε c W B P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * max (s' : ℝ) (D.fatSize β))) +
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  apply witnessMarkedRate_le_of_parts
  · exact witnessMarkedThinRate_exp_le_of_margin D marked β hβ ξ hξ T hT x s' hs' cut y hy C
      ordChart mkChart hordDet hmkDet s ε c L u a hu ha W B hL ho hq0 hq
  · exact witnessMarkedFatRate_exp_le_of_allFatMargins D marked β hβ ξ hξ T hT x s' hs' cut y hy C
      ordChart mkChart hordDet hmkDet s ε c u p r a hu ha hp W B hmargin hgap

end TiltedIsing.Impl.Transfer
