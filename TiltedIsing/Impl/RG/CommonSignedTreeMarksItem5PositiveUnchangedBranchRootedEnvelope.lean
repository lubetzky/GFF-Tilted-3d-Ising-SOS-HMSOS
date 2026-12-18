-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedProducts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedNormalizedAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor

/-! # Sum the untouched cutoff over the child request tuple -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedBranchFactor rootedBranchFactor_eq_zeroAnchor
  tsum_requestProduct prod_one_tag)

variable {D : KernelChart} {r m : ℕ}

/-- At a complete rooted label the original columns inherit the product
of the actual child envelopes. The required tag can be furnished by
any one child. A common factor `q` stays outside the sum over these
choices, including when `q = 0`. -/
theorem originalColumn_env_of_rootedRequestMass
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (F : Item5Cutoff)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) (tags : Set (Option ℕ))
    (q : ENNReal) (U T : Fin (r + 2) → ENNReal) :
    let a₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let row keep (u : Pt) (w : (a₀.children X j d).Ix) :=
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
        (X.unchangedWickTransport j m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
        (a₀.originalColumn X j d w)
    let C := rootedBranchFactor X X j d pivot v.geometry κ b t τ 0
    (∀ i, Env (rootedRequestMass X j d pivot v F κ τ i all) (U i)) →
    (∀ i, Env (rootedRequestMass X j d pivot v F κ τ i tagged) (q * T i)) →
      Env (row all) (C * ∏ i, U i) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, if i = k then T i else U i)) := by
  intro a₀ all tagged row C hU hT
  choose B₀ hB₀ hsum₀ using hU
  choose B₁ hB₁ hsum₁ using hT
  let I (i : Fin (r + 2)) := (rootedRequestFamily X j d pivot v 0 i).Ix
  let e : (a₀.children X j d).Ix ≃ ((i : Fin (r + 2)) → I i) :=
    Equiv.cast (children_Ix_eq_rootedRequests X j d pivot v 0)
  let allMajor (w : (i : Fin (r + 2)) → I i) := C * ∏ i, B₀ i (w i)
  let taggedMajor (w : (i : Fin (r + 2)) → I i) :=
    C * ∑ k, ∏ i, if i = k then B₁ i (w i) else B₀ i (w i)
  have bound (u : Pt) (w : (a₀.children X j d).Ix) :=
    originalColumn_row_le_rootedRequest_products X j d pivot v u F tags hκ hb ht τ w
  have hC (u : Pt) : rootedBranchFactor X X j d pivot v.geometry κ b t τ u = C :=
    rootedBranchFactor_eq_zeroAnchor X X j d pivot v.geometry κ b t τ u
  constructor
  · refine ⟨allMajor ∘ e, fun u w => ?_, ?_⟩
    have hraw : row all u w ≤ rootedBranchFactor X X j d pivot v.geometry κ b t τ u *
        ∏ i, rootedRequestMass X j d pivot v F κ τ i all u (e w i) := (bound u w).1
    rw [hC] at hraw
    exact hraw.trans (mul_le_mul_right (Finset.prod_le_prod fun i _ => hB₀ i u (e w i)) C)
    · change (∑' w, allMajor (e w)) ≤ _
      rw [e.tsum_eq allMajor]
      change (∑' w : (i : Fin (r + 2)) → I i, C * ∏ i, B₀ i (w i)) ≤ C * ∏ i, U i
      rw [ENNReal.tsum_mul_left, tsum_requestProduct]
      exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hsum₀ i) C
  · refine ⟨taggedMajor ∘ e, fun u w => ?_, ?_⟩
    have hraw : row tagged u w ≤ rootedBranchFactor X X j d pivot v.geometry κ b t τ u *
        ∑ k, ∏ i, rootedRequestMass X j d pivot v F κ τ i (fun ts => i = k → tagged ts) u
          (e w i) := (bound u w).2
    rw [hC] at hraw
    refine hraw.trans (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) C)
    apply Finset.prod_le_prod
    intro i _
    by_cases hik : i = k
    · have hkeep : (fun ts => i = k → tagged ts) = tagged := by simp only [hik, true_implies]
      rw [ite_eq_left hik, hkeep]
      exact hB₁ i u (e w i)
    · have hkeep : (fun ts => i = k → tagged ts) = all := by simp only [hik, false_implies, all]
      rw [ite_eq_right hik, hkeep]
      exact hB₀ i u (e w i)
    · change (∑' w, taggedMajor (e w)) ≤ _
      rw [e.tsum_eq taggedMajor]
      let F' (k : Fin (r + 2)) (w : (i : Fin (r + 2)) → I i) :=
        ∏ i, if i = k then B₁ i (w i) else B₀ i (w i)
      change (∑' w, C * ∑ k, F' k w) ≤ _
      have hflip : (∑' w, ∑ k, F' k w) = ∑ k, ∑' w, F' k w := calc
        _ = ∑' w, ∑' k, F' k w := tsum_congr fun w => (tsum_fintype (f := fun k => F' k w)).symm
        _ = ∑' k, ∑' w, F' k w := ENNReal.tsum_comm
        _ = _ := tsum_fintype (f := fun k => ∑' w, F' k w)
      rw [ENNReal.tsum_mul_left, hflip]
      calc
        _ ≤ C * ∑ k : Fin (r + 2), ∏ i, if i = k then q * T i else U i := by
          refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) C
          rw [show (∑' w, F' k w) = ∏ i, ∑' x : I i, if i = k then B₁ i x else B₀ i x from
            tsum_requestProduct (fun i x => if i = k then B₁ i x else B₀ i x)]
          apply Finset.prod_le_prod
          intro i _
          by_cases hik : i = k
          · simpa only [hik, ite_true] using hsum₁ i
          · simpa only [hik, ite_false] using hsum₀ i
        _ = _ := by
          simp_rw [prod_one_tag, ← Finset.mul_sum, mul_left_comm C q]

/-- Assemble the child occurrence envelopes with their incoming
engineering weights. Those positive weights are moved from the
children to the parent factor. The activity `q` stays outside the
tagged sum, including when it is zero. -/
theorem originalColumn_normalized_env_of_rootedRequestMass
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (F : Item5Cutoff)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) (tags : Set (Option ℕ))
    (e : Fin (r + 2) → ENNReal) (he : ∀ i, e i ≠ 0) (he' : ∀ i, e i ≠ ⊤)
    (q : ENNReal) (U T : Fin (r + 2) → ENNReal) :
    let a₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let row keep (u : Pt) (w : (a₀.children X j d).Ix) :=
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
        (X.unchangedWickTransport j m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
        (a₀.originalColumn X j d w)
    let C := rootedBranchFactor X X j d pivot v.geometry κ b t τ 0 * ∏ i, (e i)⁻¹
    (∀ i, Env (fun u a => e i * rootedRequestMass X j d pivot v F κ τ i all u a) (U i)) →
    (∀ i, Env (fun u a => e i * rootedRequestMass X j d pivot v F κ τ i tagged u a) (q * T i)) →
      Env (row all) (C * ∏ i, U i) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, if i = k then T i else U i)) := by
  intro a₀ all tagged row C hU hT
  let U' i := (e i)⁻¹ * U i
  let T' i := (e i)⁻¹ * T i
  have hU' i : Env (rootedRequestMass X j d pivot v F κ τ i all) (U' i) :=
    Item5BranchPlacementLabel.env_of_scaled (he i) (he' i) (hU i)
  have hT' i : Env (rootedRequestMass X j d pivot v F κ τ i tagged) (q * T' i) := by
    have h := Item5BranchPlacementLabel.env_of_scaled (he i) (he' i) (hT i)
    convert h using 1
    dsimp only [T']
    ac_rfl
  obtain ⟨ha, ht'⟩ := originalColumn_env_of_rootedRequestMass X j d pivot v F hκ hb ht τ tags
    q U' T' hU' hT'
  have hprod : (∏ i, U' i) = (∏ i, (e i)⁻¹) * ∏ i, U i := Finset.prod_mul_distrib
  have htag (k : Fin (r + 2)) :
      (∏ i, if i = k then T' i else U' i) =
        (∏ i, (e i)⁻¹) * ∏ i, if i = k then T i else U i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      by_cases h : i = k <;> simp only [h, ite_true, ite_false, U', T']
  rw [hprod, ← mul_assoc] at ha
  simp_rw [htag, ← Finset.mul_sum, ← mul_assoc] at ht'
  exact ⟨ha, by simpa only [C, ← mul_assoc] using ht'⟩

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
