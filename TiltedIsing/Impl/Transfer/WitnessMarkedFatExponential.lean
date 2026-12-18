-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedGeometricTail

/-! # Exponential marked fat rate from chart margins

Combines the chart margin and rooted support count with geometric summation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal

/-- A fixed gap after traversal and entropy costs gives exponential threshold decay. -/
theorem witnessMarkedFatRate_exp_le_of_allFatMargins {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c u p r a : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (hp : marked.epsilonMarked β ≤ p / 16)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      (mkChart P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ)))
    (hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
      Real.exp (-r + 12 * s + 2 * u) ≤ Real.exp (-2 * a)) :
    (∑' P, witnessChartPlace cut y s ε c W B (mkChart P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
          ordChart mkChart hordDet hmkDet).mkF P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ *
        Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  apply (witnessMarkedFatRate_le_of_allFatMargins D marked β hβ ξ hξ T hT x s' hs'
    cut y hy C ordChart mkChart hordDet hmkDet s ε c u p r hu hp W B hmargin).trans
  exact witnessMarked_sizeSum_le_geometric _ _ a _ ha
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hgap

/-- Select one chart for each marked fat support; ordinary charts cover the
remaining patterns. The selector takes the all-fat chart result as input. -/
theorem witnessMarkedFatCharts_of_shape {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (good : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P → Prop)
    (hselect : ∀ P : RGTorusPattern T,
      rgIsFatTorusPattern T P ⟨marked.epsilonMarked β, marked.epsilonMarked_pos β hβ⟩
        ⟨marked.markedRadius β, marked.markedRadius_pos β hβ⟩ →
      ∃ ch, good P ch) :
    ∃ ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
      ∀ P, marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 → good P (ch P) := by
  classical
  have hex (P : RGTorusPattern T) (hP : marked.fatEnvelope β ξ T hT x s P.1 ≠ 0) :
      ∃ ch, good P ch :=
    hselect P (marked.fat_support_shape β hβ ξ hξ T hT x s hs P hP)
  let ch (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if hP : marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 then Classical.choose (hex P hP)
    else TorusFirstTreesInputChart.ordinary P
  refine ⟨ch, ?_⟩
  intro P hP
  simpa only [ch, dif_pos hP] using Classical.choose_spec (hex P hP)

end TiltedIsing.Impl.Transfer
