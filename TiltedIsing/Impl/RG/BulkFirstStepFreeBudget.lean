-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSourceCardinality
public import TiltedIsing.Impl.RG.FirstSourcesQuantitativeRooted
import Mathlib.Tactic

/-! # Cardinality cost of the actual free edge sources

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The original edge coefficient, selected identity
patch, Gram costs and slow convolution costs are retained. Each edge
has two endpoints, independently of the input window or source set.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers TiltedIsing.Impl

/-- The fully paid spatial activity of one free source edge, with its
positive support-size reserve, is O(rho) uniformly in its location. -/
theorem firstBulkFreeSpatialActivity_weight_le
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d b a c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (A : FirstSourceEdge → ℂ) (e : FirstSourceEdge) (hA : ‖A e‖ ≤ ρ) :
    firstSourceCombinedSpatialActivity (fun e : FirstSourceEdge => Sum.inr e)
      L T D ζ d b a c (firstSourceFreeCoefficient D.weights twist A) W B e *
      rootedTreeExpWeight (ENNReal.ofReal v) (firstTreePatchSupport (firstSourceFreePatch e)) ≤
    ENNReal.ofReal ((Real.exp (12*a)*
      (6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u))*ρ) := by
  have hK := firstSourceFreeCost_nonneg D ζ d b (2*Real.exp 1*c) Cg u (by positivity)
  have henv := (firstSourceFreePatch_envelope_le D ζ d b (2*Real.exp 1*c) Cg u
    (by positivity) W B hgram e (firstSourceFreeCoefficient D.weights twist A e)).trans
      (mul_le_mul_of_nonneg_right
        (firstSourceFreeCoefficient_norm_le D.weights twist htwist A ρ hρ₁ e hA) hK)
  have hcard : (firstTreePatchSupport (firstSourceFreePatch e)).card = 2 := by
    rw [firstSourceFreePatch_support,Finset.card_image_of_injective _
      firstTreePatchVertexEquiv.injective,firstSourceFreeSupport_card]
  rw [firstTreeExpWeight_ofReal v hv,hcard]
  unfold firstSourceCombinedSpatialActivity
  simp only [firstSourceCombinedPattern,firstSourceFreePattern_size,Nat.cast_one,mul_one]
  rw [← ENNReal.ofReal_mul]
  · apply ENNReal.ofReal_le_ofReal
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right henv (Real.exp_pos (12*a)).le)
      (Real.exp_pos (v*2)).le
    norm_num only [Nat.cast_ofNat]
    rw [show v*2 = 2*v by ring] at he
    simp only [firstSourceCombinedData, show v*2 = 2*v by ring]
    apply he.trans
    calc
      _ = 2*(Real.exp (12*a)*Real.exp (2*v)*
          firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u*ρ) := by ring
      _ ≤ 6*(Real.exp (12*a)*Real.exp (2*v)*
          firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u*ρ) := by
        apply mul_le_mul_of_nonneg_right (by norm_num)
        positivity
      _ = _ := by ring
  · exact mul_nonneg (firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _
      (by positivity) _ _ _) (Real.exp_pos _).le

set_option backward.isDefEq.respectTransparency false in
/-- Canonical mixed tree roots retain the volume term for interactions
and the source-cardinality term for free sources. No effective kernel
is defined by this positive majorant. -/
theorem firstBulkCanonicalRootSum_split_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b a c Cg u v δ ρ G : ℝ)
    (hc : 0 ≤ c) (hv : 0 < v) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ ρ)
    (hrow : ∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G)
    (hinter : ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal δ)
    (window : Finset HexVertex) :
    let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u)
    (∑ x ∈ window, firstTreePatternSeries
      (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
        (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
      (firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
      (firstTreeFastEndpointEdges D (2*a)) x) ≤
      ((window.card : ℝ≥0∞)*ENNReal.ofReal δ + (J.card : ℝ≥0∞)*2*ENNReal.ofReal (H*ρ)) /
        (1-4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v)) := by
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
  let activity := firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B
  have he : support = Sum.elim
      (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
      (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
    funext p; cases p <;> rfl
  have heact : activity = Sum.elim
      (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
        (fun p => rgPlanarPatternSourceMultiplier p.1 A *
          firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
      (firstSourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val) L T D ζ d b a c
        (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B) := by
    funext p
    cases p with
    | inl p => rfl
    | inr e => simp [activity,firstSourceCombinedSpatialActivity,firstSourceCombinedCoefficient,
        firstSourceFiniteInputMap,e.property,Function.comp_def]
  have hbudget (x : HexVertex) := firstSourceCombinedSpatial_budget_le Q L T D ζ d b a c
    Cg u v δ ρ hc hv.le hδ hρ hρ₁ W B hgram twist htwist J A Afree hfree hinter x
  simp only at hbudget
  change (∑ x ∈ window, firstTreePatternSeries support activity
    (firstTreeFastEndpointEdges D (2*a)) x) ≤ _
  rw [he,heact]
  rw [← Fintype.card_coe J]
  apply firstBulkPatternSeries_window_split_bound _ _ _ _ _ v hv
    (ENNReal.ofReal G)
    (ENNReal.ofReal (δ+(Real.exp (12*a)*(6*Real.exp (2*v)*
      firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u))*ρ))
    (ENNReal.ofReal δ)
    (ENNReal.ofReal ((Real.exp (12*a)*(6*Real.exp (2*v)*
      firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u))*ρ)) 2 hrow
  · intro x
    rw [← he,← heact,← firstTreeSupportActivity_rooted_sum]
    exact hbudget x
  · intro x
    rw [← firstTreeSupportActivity_rooted_sum]
    exact hinter x
  · intro e
    rw [firstSourceFreePatch_support,Finset.card_image_of_injective _
      firstTreePatchVertexEquiv.injective,firstSourceFreeSupport_card]
  · intro e
    exact firstBulkFreeSpatialActivity_weight_le L T D ζ d b a c Cg u v ρ hc hv.le hρ hρ₁
      W B hgram twist htwist Afree e.val (hfree e.val e.property)

end TiltedIsing.Impl.RG
