-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyFreeSources
public import TiltedIsing.Impl.RG.FirstSourcesSpatialFree
import Mathlib.Tactic

/-! # Class-only pure-source cost and anchored bounds

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. Every source radius can use the same
explicit numerical cost, before the family member or source set is known.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The actual free-vertex cost is bounded solely by class constants. -/
theorem firstStepFamilySourceFreeCost_le (D : FirstStepFamilyData ι C) (member : ι)
    (c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u) :
    firstStepFamilySourceFreeCost D member c (3*C.ordinaryMass) u ≤
      (firstStepFamilyThinConstant C c u)^2 := by
  let K := firstStepFamilyThinConstant C c u
  have hW : firstStepFamilyWhiteCost D member c ≤ c*C.externalMass*Real.sqrt C.scale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.external_mass member) hc)
      (Real.sqrt_nonneg _)
  have hB : firstStepFamilyOrdinaryBlackCost D member c ≤ c*C.externalMass/Real.sqrt C.scale :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (D.external_mass member) hc)
      (Real.sqrt_nonneg _)
  have h₀ : 0 ≤ (3*C.ordinaryMass)/u := by have := C.ordinaryMass_pos; positivity
  have h₁ : 0 ≤ c*C.externalMass*Real.sqrt C.scale := by have := C.externalMass_pos; positivity
  have h₂ : 0 ≤ c*C.externalMass/Real.sqrt C.scale := by have := C.externalMass_pos; positivity
  have hWa : firstStepFamilyWhiteCost D member c + max 1 (Real.sqrt (1+u^2)) ≤ K := by
    have hm : max 1 (Real.sqrt (1+u^2)) ≤ 1+Real.sqrt (1+u^2) :=
      max_le (by linarith [Real.sqrt_nonneg (1+u^2)]) (by linarith)
    dsimp [K,firstStepFamilyThinConstant]
    linarith
  have hBa : firstStepFamilyOrdinaryBlackCost D member c + max 1 ((3*C.ordinaryMass)/u) ≤ K := by
    have hm : max 1 ((3*C.ordinaryMass)/u) ≤ 1+(3*C.ordinaryMass)/u :=
      max_le (by linarith) (by linarith)
    dsimp [K,firstStepFamilyThinConstant]
    linarith [Real.sqrt_nonneg (1+u^2)]
  unfold firstStepFamilySourceFreeCost
  have hbound : _ ≤ K*K := mul_le_mul hWa hBa ?_ ?_
  · exact hbound.trans_eq (pow_two K).symm
  · exact add_nonneg (by
      unfold firstStepFamilyOrdinaryBlackCost firstIntegrationExternalWeightedL1
      exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
        unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg _))
        ((le_max_left 1 _).trans' (by norm_num))
  · dsimp [K,firstStepFamilyThinConstant]
    positivity

/-- Aggregate the exact free-node envelopes used in the combined
Gaussian comparison on their actual reflected physical supports. -/
noncomputable def firstStepFamilySourcePaidSupportActivity
    (D : FirstStepFamilyData ι C) (member : ι) (c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ) :
    Finset HexVertex → ℝ≥0∞ :=
  firstTreeSupportActivity (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val))
    (fun e => ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e.val) c (firstSourceFreeCoefficient D.weights twist A e.val) W B))

/-- Exact support aggregation and the paid free-node estimate give the
uniform O(rho) rooted bound needed by the mixed-family series. -/
theorem firstStepFamilySourcePaidSupportActivity_rooted_bound
    (D : FirstStepFamilyData ι C) (member : ι) (c Cg u v ρ : ℝ)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u W B)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (root : HexVertex) :
    (∑' S : {S : Finset HexVertex // root ∈ S},
      firstStepFamilySourcePaidSupportActivity D member c W B twist J A S.val *
        rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
      ENNReal.ofReal ((6*Real.exp (2*v)*firstStepFamilySourceFreeCost D member c Cg u)*ρ) := by
  rw [firstStepFamilySourcePaidSupportActivity,firstTreeSupportActivity_rooted_sum,tsum_fintype]
  trans (∑ e ∈ J, if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
    ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e) c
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
        ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e) c
          (firstSourceFreeCoefficient D.weights twist A e) W B) *
          rootedTreeExpWeight (ENNReal.ofReal v) (firstTreePatchSupport (firstSourceFreePatch e)) else 0) =
      ENNReal.ofReal (if root ∈ firstTreePatchSupport (firstSourceFreePatch e) then
        firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e) c
          (firstSourceFreeCoefficient D.weights twist A e) W B * Real.exp (2*v) else 0) := by
    split_ifs
    · rw [firstTreeExpWeight_ofReal v hv,hcard,← ENNReal.ofReal_mul]
      · congr 2
        norm_num
        ring
      · exact firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ hc _ _ _
    · simp
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by
    split_ifs
    · exact mul_nonneg (firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ hc _ _ _)
        (Real.exp_pos _).le
    · rfl)]
  exact ENNReal.ofReal_le_ofReal (firstStepFamilySourceFreePaid_anchored_bound D member c Cg u v ρ
    hc hρ hρ₁ W B hgram twist htwist J A hA root)

end TiltedIsing.Impl.RG
