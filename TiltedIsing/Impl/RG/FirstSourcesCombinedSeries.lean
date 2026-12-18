-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesPaidRooted
import Mathlib.Tactic

/-! # All-order comparison for the combined physical source series

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The coefficients here are those of actual Gaussian
cumulants on the original paired words. Both interaction and pure
free-source vertices occur inside the same connected coefficient.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Exact logarithmic coefficient, with the source's 1/(r+1)!.
An input map allows window restrictions without changing the words
or merging different vertices with the same support. -/
noncomputable def firstSourceCombinedLogCoefficient {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) : ℂ :=
  (monomialBasis d).coord U (firstSourceCombinedCumulant L T D ζ radius c site
    (input ∘ i.2) (coefficient ∘ i.2)) / ((i.1+1).factorial : ℂ)

/-- Actual mixed logarithmic coefficients are dominated at all orders
by the fully paid support-tree series. No convergence premise is needed
for this comparison of nonnegative sums. -/
theorem firstSourceCombinedSeries_le_patternSeries {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (hw : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 x‖))
    (hb : ∀ p i, Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstBalanceBlackKernel (firstSourceCombinedData L T (input p)).2.2
        D.weights ζ (2*radius) i x‖)) :
    let S := fun p => (firstSourceCombinedData L T (input p)).2.2
    (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) ≤
      firstTreeWindowPatternSeries (fun p => firstTreePatchSupport (S p))
        (fun p => ENNReal.ofReal (firstTreePaddedPatchEnvelope (S p) D ζ radius a c
          (coefficient p) W B)) (firstTreeFastEndpointEdges D a) := by
  dsimp only
  unfold firstTreeWindowPatternSeries
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro r
  change (∑' p : Fin (r+1) → P, _) ≤ _
  let S := fun p => (firstSourceCombinedData L T (input p)).2.2
  calc
    _ ≤ ∑' p : Fin (r+1) → P,
        (ENNReal.ofReal (∏ v, firstTreePaddedPatchEnvelope
          (S (p v)) D ζ radius a c (coefficient (p v)) W B) *
          ∑ tree : {tree : Finset (ForestPair (Fin (r+1))) // tree ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D a)
              (firstTreePatchSupport (S (p (firstTreeLabelledParent tree j))))
              (firstTreePatchSupport (S (p j.succ)))) /
            (r.factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro p
      exact (firstTreeCumulant_factorial_bound
        (firstSourceCombinedCumulant L T D ζ radius c site (input ∘ p) (coefficient ∘ p)) r).trans
          (ENNReal.div_le_div_right (firstSourceCombinedCumulant_envelope_bound
            L T D ζ radius a c ha hc site hinj (input ∘ p) (coefficient ∘ p) Cg u W B hgram
            (fun v => hdet (p v)) hw (fun v => hb (p v))) _)
    _ = _ := by
      simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,Finset.mul_sum]
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype,firstTreePatternUnrootedTerm,
        ENNReal.ofReal_prod_of_nonneg (fun v _ =>
          firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ hc _ _ _)]
      rfl

/-- The combined physical cumulant series converges with one volume
factor, including the empty external monomial, once the paid rooted
envelopes have been bounded. This internal helper records explicitly
the convergence step needed after discharge of that criterion. -/
theorem firstSourceCombinedSeries_perVolume_of_rootedEnvelopes {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (hw : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 x‖))
    (hb : ∀ p i, Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstBalanceBlackKernel (firstSourceCombinedData L T (input p)).2.2
        D.weights ζ (2*radius) i x‖))
    (window : Finset HexVertex)
    (hwindow : ∀ p, (firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2).Nonempty ∧
      firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2 ⊆ window)
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p => firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2)
      (fun p => ENNReal.ofReal (firstTreePaddedPatchEnvelope
        (firstSourceCombinedData L T (input p)).2.2 D ζ radius a c (coefficient p) W B))
      (firstTreeFastEndpointEdges D a) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) ≤
        (window.card : ℝ≥0∞)*δ ∧
    ∀ U : Finset (Fin (2*d)),
      Summable (fun i => ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) ∧
      HasSum (fun i => firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U)
        (∑' i, firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U) := by
  have hbound := (firstSourceCombinedSeries_le_patternSeries L T D ζ radius a c ha hc site hinj
    input coefficient Cg u W B hgram hdet hw hb).trans
      (firstTreeWindowPatternSeries_le_card_mul _ _ _ window hwindow δ hrooted)
  have hfinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hδ) hbound
  refine ⟨hbound,?_⟩
  intro U
  have hle : (∑' i, ENNReal.ofReal
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) ≤
      ∑' i, ∑ V : Finset (Fin (2*d)), ENNReal.ofReal
        ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i V‖ := by
    apply ENNReal.tsum_le_tsum
    intro i
    exact Finset.single_le_sum (f := fun V : Finset (Fin (2*d)) => ENNReal.ofReal
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i V‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top hfinite hle)
  have hn : Summable (fun i =>
      ‖firstSourceCombinedLogCoefficient L T D ζ radius c site input coefficient i U‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs
  exact ⟨hn,hn.of_norm.hasSum⟩

end TiltedIsing.Impl.RG
