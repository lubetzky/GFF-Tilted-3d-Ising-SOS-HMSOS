-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedThinRate
public import TiltedIsing.Impl.Transfer.WitnessMarkedGeometricTail

/-! # Exponential bound for the marked thin rate -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- If the thin activity beats the rooted support count by a fixed margin,
its total contribution decays exponentially in the insertion threshold. -/
theorem witnessMarkedThinRate_exp_le_of_margin {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c L u a : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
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
      Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a)) :
    (∑' P, witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C ordChart mkChart
          hordDet hmkDet).mkT P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ *
        Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  exact (witnessMarkedThinRate_le D marked β hβ ξ hξ T hT x s' hs' cut y hy C ordChart mkChart
    hordDet hmkDet s ε c L u hu W B hL ho).trans
    (witnessMarked_sizeSum_le_geometric _ _ a _ ha hq0 hq)

end TiltedIsing.Impl.Transfer
