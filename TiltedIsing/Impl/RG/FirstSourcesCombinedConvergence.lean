-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedCriterion
public import TiltedIsing.Impl.RG.FirstSourcesCombinedSeries
public import TiltedIsing.Impl.RG.FirstTreesCanonicalUnmarked
public import TiltedIsing.Impl.RG.FirstTreesCanonicalVolume
import Mathlib.Tactic

/-! # Actual mixed cumulants: spatial cutoff and volume bounds

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Both types of vertex occur in the same Berezin
cumulant. Input-window restrictions apply to every input vertex.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- Original mixed coefficient, restricted to a physical input window.
The source factorial is retained and every complete vertex must lie in
the window, not only the first vertex. -/
noncomputable def firstSourceCombinedWindowCoefficient {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex P)
    (U : Finset (Fin (2*d))) : ℂ :=
  if ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (input (i.2 v))).2.2 ⊆ window then
    firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U else 0

/-- The actual mixed source cumulant allows separate spatial and leg
exponents. Its phase is identified with the actual transformed input;
no coefficient is prescribed by its majorant. -/
theorem firstSourceCombinedCumulant_separateEnvelope_bound
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius edgeExponent b c cc : ℝ)
    (he : 0 ≤ edgeExponent) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcc : c ≤ cc)
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ v, coefficient v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (p v)).2.2 D.weights).det ≠ 0)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖)) :
    let S := fun v => (firstSourceCombinedData L T (p v)).2.2
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient)‖) ≤
      ENNReal.ofReal (∏ v, firstTreePaddedPatchEnvelope (S v) D ζ radius b cc (coefficient v) W B) *
        ∑ tree : {tree : Finset (ForestPair (Fin (r+1))) // tree ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D edgeExponent)
            (firstTreePatchSupport (S (firstTreeLabelledParent tree j)))
            (firstTreePatchSupport (S j.succ)) := by
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  simp_rw [firstSourceCombinedCumulant_coordinate_norm L T D ζ radius c site p coefficient hdet]
  apply firstTreePatchCumulant_separateEnvelope_bound S D ζ radius edgeExponent b cc he
    (hc.trans hcc) coefficient _ Cg u W B hgram
  intro x
  apply (firstTreePatchConvolutionVector_budget S D ζ radius b c hb hc site hinj hs
    (fun v i => (firstBalanceBlackKernel_weightedL1_le (S v) D.weights ζ
      (2*radius) i b hb hs).1) x).trans
  exact firstTreePatchExternalBudget_mono_cost S D ζ radius b hcc x

/-- The entire physical mixed cumulant series has a single volume
factor. The explicit rooted premise is an internal helper premise; the
canonical discharge is `firstSourceCombinedCriterion_of_externalInputs`.
-/
theorem firstSourceCombinedWindow_perVolume_of_rooted {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius edgeExponent b c cc : ℝ)
    (he : 0 ≤ edgeExponent) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcc : c ≤ cc)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (hne : ∀ p, (firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2).Nonempty)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hroot : ∀ x, firstTreePatternSeries
      (fun p => firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2)
      (fun p => ENNReal.ofReal (firstTreePaddedPatchEnvelope
        (firstSourceCombinedData L T (input p)).2.2 D ζ radius b cc (coefficient p) W B))
      (firstTreeFastEndpointEdges D edgeExponent) x ≤ C)
    (window : Finset HexVertex) :
    (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) ≤
        (window.card : ℝ≥0∞)*C ∧
    ∀ U : Finset (Fin (2*d)),
      Summable (fun i => ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        input coefficient window i U‖) ∧
      HasSum (fun i => firstSourceCombinedWindowCoefficient L T D ζ radius c site
        input coefficient window i U)
        (∑' i, firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U) := by
  let support := fun p => firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2
  let activity := fun p => ENNReal.ofReal (firstTreePaddedPatchEnvelope
    (firstSourceCombinedData L T (input p)).2.2 D ζ radius b cc (coefficient p) W B)
  let k := firstTreeFastEndpointEdges D edgeExponent
  have hbound : (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) ≤
        (window.card : ℝ≥0∞)*C := by
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → P,
          if support (p 0) ⊆ window then
            firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases hall : ∀ v, support (p v) ⊆ window
        · simp only [firstSourceCombinedWindowCoefficient,show
            (∀ v, firstTreePatchSupport (firstSourceCombinedData L T (input (p v))).2.2 ⊆ window)
            from hall,forall_const,ite_true,show support (p 0) ⊆ window from hall 0,
            firstSourceCombinedLogCoefficient]
          apply (firstTreeCumulant_factorial_bound
            (firstSourceCombinedCumulant L T D ζ radius c site (input ∘ p) (coefficient ∘ p)) r).trans
          apply (ENNReal.div_le_div_right (firstSourceCombinedCumulant_separateEnvelope_bound
            L T D ζ radius edgeExponent b c cc he hb hc hcc site hinj (input ∘ p)
            (coefficient ∘ p) Cg u W B hgram (fun v => hdet (p v)) hs) _).trans_eq
          simp only [firstTreePatternTupleWeight,firstTreePatternUnrootedTerm,
            ENNReal.ofReal_prod_of_nonneg (fun v _ =>
              firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ (hc.trans hcc) _ _ _),
            ← Finset.mul_sum]
          rfl
        · simp only [firstSourceCombinedWindowCoefficient,show
            ¬ (∀ v, firstTreePatchSupport (firstSourceCombinedData L T (input (p v))).2.2 ⊆ window)
            from hall,ite_false,norm_zero,ENNReal.ofReal_zero,Finset.sum_const_zero]
          exact bot_le
      _ ≤ ∑ x ∈ window, firstTreePatternSeries support activity k x :=
        firstTreePatternTupleWeight_window_le support activity k window hne
      _ ≤ _ := by
        simpa only [Finset.sum_const,nsmul_eq_mul] using
          Finset.sum_le_sum (s := window) (fun x _ => hroot x)
  refine ⟨hbound,?_⟩
  intro U
  have hle : (∑' i : FirstTreeInputTupleIndex P, ENNReal.ofReal
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) ≤
      ∑' i, ∑ V : Finset (Fin (2*d)), ENNReal.ofReal
        ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i V‖ := by
    apply ENNReal.tsum_le_tsum
    intro i
    exact Finset.single_le_sum (f := fun V => ENNReal.ofReal
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i V‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  have hh := ENNReal.summable_toReal
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hC) (hle.trans hbound))
  have hn : Summable (fun i : FirstTreeInputTupleIndex P =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site input coefficient window i U‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  exact ⟨hn,hn.of_norm.hasSum⟩

end TiltedIsing.Impl.RG
