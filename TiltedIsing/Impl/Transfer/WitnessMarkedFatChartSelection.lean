-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedFatExponential

/-! # Selecting the marked fat charts

Specializes the all-fat chart budget to the support of the marked fat envelope.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- The all-fat budget selects simultaneous determinant and activity bounds for
all marked fat nodes, at its original cutoff and Gram representation. -/
theorem witnessMarkedFatCharts_of_allFatBudget {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c q p : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hbudget : ∀ P : RGTorusPattern T,
      rgIsFatTorusPattern T P ⟨marked.epsilonMarked β, marked.epsilonMarked_pos β hβ⟩
        ⟨marked.markedRadius β, marked.markedRadius_pos β hβ⟩ →
      ∃ ch : TorusFirstTreesInputChart P,
        (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        ∀ z : ℂ, ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
          ch.activity cut y q (c * Real.exp q) z W B ≤
            Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ))) :
    ∃ ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
      ∀ P, marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 →
        ((ch P).patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        ∀ z : ℂ, ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
          (ch P).activity cut y q (c * Real.exp q) z W B ≤
            Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ)) := by
  exact witnessMarkedFatCharts_of_shape D marked β hβ ξ hξ T hT x s hs _ hbudget

/-- A pressure reserve absorbs both the support count and traversal costs. -/
theorem witnessMarkedFat_pressureGap (p entropy traversal : ℝ)
    (hp : 0 ≤ p) (hentropy : entropy ≤ p / 16) (htraversal : traversal ≤ p / 8) :
    Real.exp entropy * Real.exp (-(p / 2) + traversal) ≤ Real.exp (-2 * (p / 8)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The all-fat chart budget and the two pressure reserves give the marked fat
rate at the same cutoff. -/
theorem witnessMarkedFatRate_exp_le_of_chartBudget {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (s ε c u p : ℝ) (hu : 0 ≤ u) (hp : 0 < p)
    (heps : marked.epsilonMarked β ≤ p / 16)
    (hentropy : marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ) ≤ p / 16)
    (htraversal : 12 * s + 2 * u ≤ p / 8)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hbudget : ∀ P : RGTorusPattern T,
      rgIsFatTorusPattern T P ⟨marked.epsilonMarked β, marked.epsilonMarked_pos β hβ⟩
        ⟨marked.markedRadius β, marked.markedRadius_pos β hβ⟩ →
      ∃ ch : TorusFirstTreesInputChart P,
        (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
        ∀ z : ℂ, ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
          ch.activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤
            Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ))) :
    ∃ mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
    ∃ hmkDet : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0,
      (∑' P, witnessChartPlace cut y s ε c W B (mkChart P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
          ordChart mkChart hordDet hmkDet).mkF P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-(p / 8)))⁻¹ *
        Real.exp (-(p / 8) * max (s' : ℝ) (D.fatSize β))) := by
  obtain ⟨ch, hch⟩ := witnessMarkedFatCharts_of_allFatBudget D marked β hβ ξ hξ T hT x s' hs'
    cut y c (2 * s + ε) p W B hbudget
  have hdet : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      ((ch P).patchMatrix cut.cutoff.weights y).det ≠ 0 := fun P hP => (hch P hP).1
  refine ⟨ch, hdet, ?_⟩
  apply witnessMarkedFatRate_exp_le_of_allFatMargins D marked β hβ ξ hξ T hT x s' hs'
    cut y hy C ordChart ch hordDet hdet s ε c u p (p / 2) (p / 8) hu (by positivity)
    heps W B (fun P hP => (hch P hP).2)
  simpa only [add_assoc] using
    witnessMarkedFat_pressureGap p (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ))
      (12 * s + 2 * u) hp.le hentropy htraversal

end TiltedIsing.Impl.Transfer
