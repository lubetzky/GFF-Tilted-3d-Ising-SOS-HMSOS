-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCanonicalConvergence
public import TiltedIsing.Impl.RG.FirstSourcesSpatialCriterion
public import TiltedIsing.Impl.RG.FirstSourcesSpatialFree
public import TiltedIsing.Impl.RG.FirstSourcesCombinedConvergence
import Mathlib.Tactic

/-! # The spatial source criterion also controls the extensive constant

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Dropping the positive geometric reserve recovers the
unmarked input-rooted estimate with the very same cutoff and parameters.
Thus one parameter choice controls both the global nonconstant kernel
and the per-volume constant.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Increasing the vertex activity increases the actual labelled-tree sum. -/
theorem firstSourcePatternSeries_mono_activity {P X : Type*}
    (support : P → Finset X) (a b : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (h : ∀ p, a p ≤ b p) (root : X) :
    firstTreePatternSeries support a k root ≤ firstTreePatternSeries support b k root := by
  unfold firstTreePatternSeries
  apply ENNReal.tsum_le_tsum
  intro r
  apply ENNReal.div_le_div_right
  apply ENNReal.tsum_le_tsum
  intro T
  apply ENNReal.tsum_le_tsum
  intro p
  unfold firstTreePatternParentTerm
  apply mul_le_mul' _ le_rfl
  split_ifs
  · exact Finset.prod_le_prod' (fun i hi => h (p i))
  · exact le_rfl

/-- The spatial mixed criterion implies the extensive window bound
without changing any parameter, selected patch, or source coefficient. -/
theorem firstSourceSpatial_window_perVolume_of_rooted
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius nodeExponent a c : ℝ)
    (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent) (hc : 0 ≤ c)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (hne : ∀ p, (firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2).Nonempty)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hroot : ∀ x, firstTreePatternSeries
      (fun p => firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2)
      (firstSourceCombinedSpatialActivity input L T D ζ radius nodeExponent a c coefficient W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ C)
    (window : Finset HexVertex) :
    (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) ≤
        (window.card : ℝ≥0∞)*C ∧
      ∀ U, Summable (fun i : FirstTreeInputTupleIndex P =>
        ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) ∧
      HasSum (fun i => firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U)
        (∑' i, firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U) := by
  have hcc : c ≤ 2*Real.exp 1*c := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  apply firstSourceCombinedWindow_perVolume_of_rooted L T D ζ radius (2*a) nodeExponent c
    (2*Real.exp 1*c) (by positivity) hn hc hcc site hinj input coefficient Cg u W B hgram
      hdet hs hne C hC _ window
  intro x
  apply (firstSourcePatternSeries_mono_activity _ _ _ _ _ x).trans (hroot x)
  intro p
  unfold firstSourceCombinedSpatialActivity
  apply ENNReal.ofReal_le_ofReal
  apply le_mul_of_one_le_right
  · exact firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ (by positivity) _ _ _
  · exact Real.one_le_exp (by positivity)

end TiltedIsing.Impl.RG
