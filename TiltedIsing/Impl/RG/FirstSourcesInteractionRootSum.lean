-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionWindow
public import TiltedIsing.Impl.RG.FirstSourcesCombinedConvergence
import Mathlib.Tactic

/-! # Actual window cumulants with a local root sum

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The first (firstSourceFiniteInputMap J) remains rooted at its physical support,
and the bound is the sum of its local tree budgets. No uniform root
supremum is taken before summing the volume and free-source costs.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- A finite sum of local root budgets controls every actual mixed
Berezin cumulant, including its constant coefficient. -/
theorem firstSourceInteractionWindow_bound_of_rootSum
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius edgeExponent b c cc : ℝ)
    (he : 0 ≤ edgeExponent) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcc : c ≤ cc)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (Cg u : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2 D.weights).det ≠ 0)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (hne : ∀ p, (firstTreePatchSupport (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2).Nonempty)
    (window : Finset HexVertex) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hroot : (∑ x ∈ firstSourceInteractionBoundingWindow L T J window, firstTreePatternSeries
      (fun p => firstTreePatchSupport (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2)
      (fun p => if p ∈ firstSourceInteractionWindowInputSet L T J window then
        ENNReal.ofReal (firstTreePaddedPatchEnvelope
          (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2 D ζ radius b cc (coefficient p) W B) else 0)
      (firstTreeFastEndpointEdges D edgeExponent) x) ≤ C) :
    (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U‖) ≤
        C ∧
    ∀ U : Finset (Fin (2*d)),
      Summable (fun i => ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site
        J coefficient window i U‖) ∧
      HasSum (fun i => firstSourceInteractionWindowCoefficient L T D ζ radius c site
        J coefficient window i U)
        (∑' i, firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U) := by
  let support := fun p => firstTreePatchSupport (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2
  let activity := fun p => if p ∈ firstSourceInteractionWindowInputSet L T J window then
    ENNReal.ofReal (firstTreePaddedPatchEnvelope
      (firstSourceCombinedData L T ((firstSourceFiniteInputMap J) p)).2.2 D ζ radius b cc (coefficient p) W B) else 0
  let k := firstTreeFastEndpointEdges D edgeExponent
  have hbound : (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U‖) ≤
        C := by
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → (FirstSourceFiniteInput J),
          if support (p 0) ⊆ firstSourceInteractionBoundingWindow L T J window then
            firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases hall : ∀ v, p v ∈ firstSourceInteractionWindowInputSet L T J window
        · have hsub : support (p 0) ⊆ firstSourceInteractionBoundingWindow L T J window :=
            firstSourceInteractionWindow_support_subset L T J window _ (hall 0)
          simp only [firstSourceInteractionWindowCoefficient,hall,forall_const,ite_true,hsub,
            firstSourceCombinedLogCoefficient]
          apply (firstTreeCumulant_factorial_bound
            (firstSourceCombinedCumulant L T D ζ radius c site
              (firstSourceFiniteInputMap J ∘ p) (coefficient ∘ p)) r).trans
          apply (ENNReal.div_le_div_right (firstSourceCombinedCumulant_separateEnvelope_bound
            L T D ζ radius edgeExponent b c cc he hb hc hcc site hinj
            (firstSourceFiniteInputMap J ∘ p) (coefficient ∘ p)
            Cg u W B hgram (fun v => hdet (p v)) hs) _).trans_eq
          have hact (v) : activity (p v) = ENNReal.ofReal (firstTreePaddedPatchEnvelope
              (firstSourceCombinedData L T (firstSourceFiniteInputMap J (p v))).2.2
                D ζ radius b cc (coefficient (p v)) W B) := by
            exact if_pos (hall v)
          simp only [firstTreePatternTupleWeight,firstTreePatternUnrootedTerm,hact,
            ENNReal.ofReal_prod_of_nonneg (fun v _ =>
              firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ (hc.trans hcc) _ _ _),
            ← Finset.mul_sum]
          rfl
        · simp only [firstSourceInteractionWindowCoefficient,hall,forall_const,ite_false,norm_zero,
            ENNReal.ofReal_zero,Finset.sum_const_zero]
          exact bot_le
      _ ≤ ∑ x ∈ firstSourceInteractionBoundingWindow L T J window, firstTreePatternSeries support activity k x :=
        firstTreePatternTupleWeight_window_le support activity k (firstSourceInteractionBoundingWindow L T J window) hne
      _ ≤ _ := hroot
  refine ⟨hbound,?_⟩
  intro U
  have hle : (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ENNReal.ofReal
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U‖) ≤
      ∑' i, ∑ V : Finset (Fin (2*d)), ENNReal.ofReal
        ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i V‖ := by
    apply ENNReal.tsum_le_tsum
    intro i
    exact Finset.single_le_sum (f := fun V => ENNReal.ofReal
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i V‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  have hh := ENNReal.summable_toReal
    (ne_top_of_le_ne_top hC (hle.trans hbound))
  have hn : Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i U‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  exact ⟨hn,hn.of_norm.hasSum⟩

end TiltedIsing.Impl.RG
