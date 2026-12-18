-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSpatialWindow
import Mathlib.Tactic

/-! # Quantitative source contribution to the rooted criterion

Proposition 5.12 [`prop:conditional-first-step`]; Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The interaction and pure-source
activities are added before tree summation. The latter retains its
linear dependence on the source radius instead of being absorbed into
a fixed convergence constant.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Below half the geometric-series threshold, the full labelled-tree
sum is at most twice its rooted activity budget. -/
theorem firstSourcePatternSeries_le_twice_budget {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (v G δ : ℝ) (hv : 0 < v) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G)
    (hbudget : ∀ x, (∑' p, if x ∈ support p then
      activity p * rootedTreeExpWeight (ENNReal.ofReal v) (support p) else 0) ≤ ENNReal.ofReal δ)
    (hsmall : 8*G*δ ≤ v) (root : X) :
    firstTreePatternSeries support activity k root ≤ ENNReal.ofReal (2*δ) := by
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal v) ≤ (1/2 : ℝ≥0∞) := by
    have he : 4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal v) =
        ENNReal.ofReal (4*(G*δ/v)) := by
      conv_rhs => rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_div_of_pos hv,ENNReal.ofReal_mul hG]
      norm_num
    rw [he]
    have hr : 4*(G*δ/v) ≤ (1/2 : ℝ) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hv).mpr
      nlinarith
    have hh := ENNReal.ofReal_le_ofReal hr
    have hhalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalf] at hh
    exact hh
  have hden : (1/2 : ℝ≥0∞) ≤ 1-4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal v) := by
    have hh := tsub_le_tsub_left hq (1 : ℝ≥0∞)
    norm_num at hh ⊢
    exact hh
  apply (firstTreePatternSeries_bound support activity k v hv (ENNReal.ofReal G)
    (ENNReal.ofReal δ) hrow hbudget root).trans
  calc
    _ ≤ ENNReal.ofReal δ/(1/2 : ℝ≥0∞) := by gcongr
    _ = ENNReal.ofReal (2*δ) := by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [mul_comm]

/-- The actual spatial rooted activity budget is the interaction budget
plus a constant times the pure-source radius. -/
theorem firstSourceCombinedSpatial_budget_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b a c Cg u v δ ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ ρ)
    (hinter : ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ d b a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal δ)
    (root : HexVertex) :
    let input := firstSourceFiniteInputMap J
    let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ d b (2*Real.exp 1*c) Cg u)
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstTreeSupportActivity
        (fun p => firstTreePatchSupport (firstSourceCombinedData L T (input p)).2.2)
        (firstSourceCombinedSpatialActivity input L T D ζ d b a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ input) W B) S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal (δ+H*ρ) := by
  let support := fun p : FirstSourceFiniteInput J =>
    firstTreePatchSupport (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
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
  change (∑' S : {S : Finset HexVertex // root ∈ S},
    firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ _
  rw [he,heact,firstSourceSupportActivity_sum]
  simp_rw [add_mul,ENNReal.tsum_add]
  apply (add_le_add (hinter root) (firstSourceSpatialFree_rooted_bound L T D ζ d b a c Cg u v ρ
    hc hv hρ hρ₁ W B hgram twist htwist J Afree hfree root)).trans_eq
  rw [← ENNReal.ofReal_add hδ (by
    have := firstSourceFreeCost_nonneg D ζ d b (2*Real.exp 1*c) Cg u (by positivity)
    positivity)]

end TiltedIsing.Impl.RG
