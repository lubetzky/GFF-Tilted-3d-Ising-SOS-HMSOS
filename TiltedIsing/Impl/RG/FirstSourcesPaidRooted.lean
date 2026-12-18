-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFreeCosts
import Mathlib.Tactic

/-! # Rooted criterion with the fully paid pure-source envelope

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. In the mixed-family tree bound a free source pays its
actual ordinary Gram and slow convolution costs. The source radius is
chosen after these cutoff costs and before the source set.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge TiltedIsing.Impl

/-- Aggregate the exact free-node envelopes used in the combined
Gaussian comparison on their actual reflected physical supports. -/
noncomputable def firstSourcePaidSupportActivity
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ) :
    Finset HexVertex → ℝ≥0∞ :=
  firstTreeSupportActivity (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val))
    (fun e => ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstSourceFreePatch e.val)
      D ζ d a c (firstSourceFreeCoefficient D.weights twist A e.val) W B))

/-- Exact support aggregation and the paid free-node estimate give the
uniform O(rho) rooted bound needed by the mixed-family series. -/
theorem firstSourcePaidSupportActivity_rooted_bound
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (root : HexVertex) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstSourcePaidSupportActivity D ζ d a c W B twist J A S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
      ENNReal.ofReal ((6*Real.exp (2*v)*firstSourceFreeCost D ζ d a c Cg u)*ρ) := by
  rw [firstSourcePaidSupportActivity,firstTreeSupportActivity_rooted_sum,tsum_fintype]
  trans (∑ e ∈ J, if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
    ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstSourceFreePatch e) D ζ d a c
      (firstSourceFreeCoefficient D.weights twist A e) W B) *
      rootedTreeExpWeight (ENNReal.ofReal v) (firstTreePatchSupport (firstSourceFreePatch e)) else 0)
  · apply le_of_eq
    apply Finset.sum_bij (fun e _ => e.val)
    · intro e he
      exact e.property
    · intro e he f hf h
      exact Subtype.ext h
    · intro e he
      exact ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩
    · intro e he
      split_ifs <;> rfl
  have hcard (e : FirstSourceEdge) : (firstTreePatchSupport (firstSourceFreePatch e)).card = 2 := by
    rw [firstSourceFreePatch_support,Finset.card_image_of_injective _
      firstTreePatchVertexEquiv.injective,firstSourceFreeSupport_card]
  have he (e : FirstSourceEdge) :
      (if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
        ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstSourceFreePatch e) D ζ d a c
          (firstSourceFreeCoefficient D.weights twist A e) W B) *
          rootedTreeExpWeight (ENNReal.ofReal v) (firstTreePatchSupport (firstSourceFreePatch e)) else 0) =
      ENNReal.ofReal (if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
        firstTreePaddedPatchEnvelope (firstSourceFreePatch e) D ζ d a c
          (firstSourceFreeCoefficient D.weights twist A e) W B * Real.exp (2*v) else 0) := by
    split_ifs
    · rw [firstTreeExpWeight_ofReal v hv,hcard,← ENNReal.ofReal_mul]
      · congr 2
        norm_num
        ring
      · exact firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ hc _ _ _
    · simp
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by
    split_ifs
    · exact mul_nonneg (firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _ hc _ _ _)
        (Real.exp_pos _).le
    · rfl)]
  exact ENNReal.ofReal_le_ofReal (firstSourceFreePaid_anchored_bound D ζ d a c Cg u v ρ
    hc hρ hρ₁ W B hgram twist htwist J A hA root)

/-- The strict interaction margin absorbs the *paid* source envelopes,
uniformly over all finite source sets. Together with the finite mixed
Gaussian comparison this supplies the combined tree criterion. -/
theorem firstSourcePaid_rooted_stable_of_margin
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d a c Cg u₀ : ℝ)
    (hc : 0 ≤ c) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (b : Finset HexVertex → ℝ≥0∞) (k : HexVertex → HexVertex → ℝ≥0∞)
    (G u δ : ℝ) (hG : 0 ≤ G) (hu : 0 < u) (hδ : 0 ≤ δ)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G)
    (hb : ∀ x : HexVertex, (∑' S : {S : Finset HexVertex // x ∈ S},
      b S.val * rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ ENNReal.ofReal δ)
    (hmargin : G*δ < u) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ),
      (∀ e ∈ J, ‖A e‖ ≤ ρ) → ∀ S : Finset HexVertex,
        treeSum (fun S => b S + firstSourcePaidSupportActivity D ζ d a c W B twist J A S) k S ≤
          (b S + firstSourcePaidSupportActivity D ζ d a c W B twist J A S) *
            rootedTreeExpWeight (ENNReal.ofReal u) S := by
  have hK := firstSourceFreeCost_nonneg D ζ d a c Cg u₀ hc
  obtain ⟨r,hr,hstable⟩ := firstSourceRooted_stable_of_margin b k G u δ
    (6*Real.exp (2*u)*firstSourceFreeCost D ζ d a c Cg u₀) hG hu hδ
    (by positivity) hrow hb hmargin
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro ρ hρ hρsmall twist htwist J A hA S
  apply hstable ρ hρ (hρsmall.trans (min_le_left _ _))
    (firstSourcePaidSupportActivity D ζ d a c W B twist J A) _ S
  intro root
  exact firstSourcePaidSupportActivity_rooted_bound D ζ d a c Cg u₀ u ρ hc hu.le hρ
    (hρsmall.trans (min_le_right _ _)) W B hgram twist htwist J A hA root

end TiltedIsing.Impl.RG
