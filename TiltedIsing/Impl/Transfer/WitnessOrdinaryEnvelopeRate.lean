-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessOrdinaryRate
public import TiltedIsing.Impl.Transfer.WitnessSlotSplitEnvelope

/-! # Ordinary rooted rate for the envelope split

The first-step thin and fat budgets imply the ordinary rate of the marked-tree
estimate, with the internal traversal charged to the common reserve.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- The zero-source ordinary part of the envelope split satisfies the sum of
its thin and fat first-step budgets. -/
theorem witnessOrdinaryEnvelopeRate_le_of_budgets {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (s ε c v v' : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (hreserve : v + 6 * s ≤ v')
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (δt δf : ℝ≥0∞)
    (ht : (∑' P, if root ∈ rgTorusPatternSupport P then
      ENNReal.ofReal ((TorusFirstTreesInputChart.ordinary P).activity cut y (2 * s + ε)
        (c * Real.exp (2 * s + ε))
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P) W B) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v') (rgTorusPatternSupport P) else 0) ≤ δt)
    (hf : (∑' P, if root ∈ rgTorusPatternSupport P then
      ENNReal.ofReal ((ordChart P).activity cut y (2 * s + ε)
        (c * Real.exp (2 * s + ε))
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y P) W B) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v') (rgTorusPatternSupport P) else 0) ≤ δf) :
    (∑' P, if root ∈ rgTorusPatternSupport P then
      (witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
        ordChart mkChart hordDet hmkDet).ordPlace s ε c W B P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤ δt + δf := by
  exact witnessOrdinaryRate_le_of_budgets cut y s ε c v v' hs hv hreserve W B
    (fun P => TorusFirstTreesInputChart.ordinary P) ordChart
    (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y)
    (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C cut.cutoff.weights y) root δt δf ht hf

end TiltedIsing.Impl.Transfer
