-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepFreeBudget
public import TiltedIsing.Impl.RG.BulkFirstStepInteractionBudgets
public import TiltedIsing.Impl.RG.FirstSourcesInteractionRootSum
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

/-- Restricting the left summand leaves every member of the right summand. -/
theorem firstBulkSum_restrictInteraction {P Q X : Type*}
    (support : P → Finset X) (activity : P → ℝ≥0∞) (freeActivity : Q → ℝ≥0∞)
    (window : Finset X) :
    (fun p : P ⊕ Q => if (match p with
      | .inl q => support q ⊆ window
      | .inr _ => True) then Sum.elim activity freeActivity p else 0) =
      Sum.elim (fun p => if support p ⊆ window then activity p else 0) freeActivity := by
  funext p
  cases p with
  | inl p =>
    simp only [Sum.elim_inl]
    split_ifs <;> rfl
  | inr q => simp only [Sum.elim_inr,ite_true]

/-- Decompose the actual paid canonical activity into its two input types. -/
theorem firstBulkCombinedSpatialActivity_eq_sum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ) :
    firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B =
    Sum.elim
      (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
        (fun p => rgPlanarPatternSourceMultiplier p.1 A *
          firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
      (firstSourceCombinedSpatialActivity (fun e : J => Sum.inr e.val) L T D ζ d b a c
        (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B) := by
  funext p
  cases p with
  | inl p => rfl
  | inr e =>
    simp [firstSourceCombinedSpatialActivity,firstSourceCombinedCoefficient,
      firstSourceFiniteInputMap,e.property,Function.comp_def]

/-- Each untransformed edge source has exactly two physical endpoints. -/
theorem firstBulkFreePatch_card (e : FirstSourceEdge) :
    (firstTreePatchSupport (firstSourceFreePatch e)).card = 2 := by
  rw [firstSourceFreePatch_support,Finset.card_image_of_injective _
    firstTreePatchVertexEquiv.injective,firstSourceFreeSupport_card]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical mixed tree roots retain the volume term for interactions
and the source-cardinality term for free sources. No effective kernel
is defined by this positive majorant. -/
theorem firstBulkCanonicalInteractionRootSum_split_bound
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
    (∑ x ∈ firstSourceInteractionBoundingWindow L T J window, firstTreePatternSeries
      (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
        (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
      (fun p => if p ∈ firstSourceInteractionWindowInputSet L T J window then
        firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B p else 0)
      (firstTreeFastEndpointEdges D (2*a)) x) ≤
      ((window.card : ℝ≥0∞)*ENNReal.ofReal δ + (J.card : ℝ≥0∞)*2*ENNReal.ofReal (H*ρ)) /
        (1-4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v)) := by
  classical
  letI : DecidableEq HexVertex := fun _ _ => Classical.propDecidable _
  let si := fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2
  let sf := fun e : J => firstTreePatchSupport (firstSourceFreePatch e.val)
  let ai := firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
    (fun p => rgPlanarPatternSourceMultiplier p.1 A *
      firstTreeCanonicalInputCoefficient Q D.weights twist p) W B
  let af := firstSourceCombinedSpatialActivity (fun e : J => Sum.inr e.val) L T D ζ d b a c
    (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B
  let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u)
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
  let activity := firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B
  have he : support = Sum.elim si sf := by funext p; cases p <;> rfl
  have heact : activity = Sum.elim ai af :=
    firstBulkCombinedSpatialActivity_eq_sum Q L T D ζ d b a c W B twist J A Afree
  have hmask : (fun p => if p ∈ firstSourceInteractionWindowInputSet L T J window then activity p else 0) =
      Sum.elim (fun p => if si p ⊆ window then ai p else 0) af := by
    rw [heact]
    funext p
    cases p with
    | inl p =>
      simp only [firstSourceInteractionWindowInputSet,firstSourceWindowInputSet,
        Set.mem_setOf_eq,Sum.elim_inl,si] <;> split_ifs <;> rfl
    | inr e =>
      simp only [firstSourceInteractionWindowInputSet,firstSourceWindowInputSet,
        Set.mem_setOf_eq,Sum.elim_inr,ite_true]
  have hbudget (x : HexVertex) :
      (∑' p : FirstSourceFiniteInput J,
        if x ∈ Sum.elim si sf p then Sum.elim ai af p *
          rootedTreeExpWeight (ENNReal.ofReal v) (Sum.elim si sf p) else 0) ≤
        ENNReal.ofReal (δ+H*ρ) := by
    have hb := firstSourceCombinedSpatial_budget_le Q L T D ζ d b a c
      Cg u v δ ρ hc hv.le hδ hρ hρ₁ W B hgram twist htwist J A Afree hfree hinter x
    rw [← firstTreeSupportActivity_rooted_sum]
    change (∑' S : {S : Finset HexVertex // x ∈ S},
      firstTreeSupportActivity support activity S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ _ at hb
    simpa only [he,heact] using hb
  have hi (x : HexVertex) :
      (∑' p, if x ∈ si p then ai p * rootedTreeExpWeight (ENNReal.ofReal v) (si p) else 0) ≤
        ENNReal.ofReal δ := by
    rw [← firstTreeSupportActivity_rooted_sum]
    exact hinter x
  have hsize (e : J) : (sf e).card ≤ 2 := by
    exact (firstBulkFreePatch_card e.val).le
  have hf (e : J) : af e * rootedTreeExpWeight (ENNReal.ofReal v) (sf e) ≤
      ENNReal.ofReal (H*ρ) :=
    firstBulkFreeSpatialActivity_weight_le L T D ζ d b a c Cg u v ρ hc hv.le hρ hρ₁
      W B hgram twist htwist Afree e.val (hfree e.val e.property)
  have h := firstBulkPatternSeries_interactionWindow_split_bound si sf ai af
    (firstTreeFastEndpointEdges D (2*a)) v hv (ENNReal.ofReal G)
    (ENNReal.ofReal (δ+H*ρ)) (ENNReal.ofReal δ) (ENNReal.ofReal (H*ρ)) 2
    hrow hbudget hi hsize hf window (firstSourceInteractionBoundingWindow L T J window)
  change (∑ x ∈ firstSourceInteractionBoundingWindow L T J window,
    firstTreePatternSeries support
      (fun p => if p ∈ firstSourceInteractionWindowInputSet L T J window then activity p else 0)
      (firstTreeFastEndpointEdges D (2*a)) x) ≤ _
  simpa only [H,he,hmask,Fintype.card_coe,Nat.cast_ofNat] using h

end TiltedIsing.Impl.RG
