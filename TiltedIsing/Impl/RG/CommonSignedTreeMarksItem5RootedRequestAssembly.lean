-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor

/-! # Assemble the two original branch envelopes at a fixed rooted label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5RemainderSlot (trimOccurrenceMass)

private theorem tsum_requestProduct {n : ℕ} {I : Fin n → Type}
    (mass : ∀ i, I i → ENNReal) :
    (∑' x : (i : Fin n) → I i, ∏ i, mass i (x i)) = ∏ i, ∑' x, mass i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv I
    have h (x : I 0 × ((i : Fin n) → I i.succ)) :
        (∏ i, mass i (e x i)) = mass 0 x.1 * ∏ i : Fin n, mass i.succ (x.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _ = ∑' x : I 0 × ((i : Fin n) → I i.succ), ∏ i, mass i (e x i) :=
        (e.tsum_eq _).symm
      _ = ∑' x : I 0, mass 0 x * ∑' y : (i : Fin n) → I i.succ, ∏ i, mass i.succ (y i) := by
        simp_rw [h, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
      _ = _ := by rw [ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private theorem prod_one_tag {n : ℕ} (k : Fin n) (q : ENNReal) (U T : Fin n → ENNReal) :
    (∏ i, if i = k then q * T i else U i) = q * ∏ i, if i = k then T i else U i := by
  have h (i : Fin n) : (if i = k then q * T i else U i) =
      (if i = k then q else 1) * (if i = k then T i else U i) := by
    by_cases hi : i = k <;> simp only [hi, ite_true, ite_false, one_mul]
  simp_rw [h, Finset.prod_mul_distrib]
  simp

/-- A child carrier on the actual ordered requests of a rooted complete
label, before or after restoring the current first-source pin. -/
noncomputable abbrev rootedRequestFamily {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) : Item5AddressFamily :=
  let R := rootedRequest X Y j d pivot v u i
  Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) R.1 R.2

/-- One restored occurrence at the original weighted cutoff, with its
own joined cover and the tag restriction for the chosen child. -/
@[expose] noncomputable def rootedRequestMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (F : Item5Cutoff)
    (κ τ : ℝ) (i : Fin (r + 2)) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) : ENNReal :=
  let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ z)
      (anchor ∘ (List.ofFn q.2.val).get) addr.1 i))) *
    trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u i) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) 1 (rootedRequestEquiv X Y j d pivot v u i a)

/-- At a complete rooted label the original columns inherit the product
of the actual child envelopes. The required tag can be furnished by
any one child. A common factor `q` stays outside the sum over these
choices, including when `q = 0`. -/
theorem originalColumn_env_of_rootedRequestMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (F : Item5Cutoff)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) (tags : Set (Option ℕ))
    (q : ENNReal) (U T : Fin (r + 2) → ENNReal) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let row keep (u : Pt) (w : (childFamily X Y j d a₀).Ix) :=
      item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
        (originalColumn X Y j d a₀ w)
    let C := rootedBranchFactor X Y j d pivot v κ b t τ 0
    (∀ i, Env (rootedRequestMass X Y j d pivot v F κ τ i all) (U i)) →
    (∀ i, Env (rootedRequestMass X Y j d pivot v F κ τ i tagged) (q * T i)) →
      Env (row all) (C * ∏ i, U i) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, if i = k then T i else U i)) := by
  intro a₀ all tagged row C hU hT
  choose B₀ hB₀ hsum₀ using hU
  choose B₁ hB₁ hsum₁ using hT
  let I (i : Fin (r + 2)) := (rootedRequestFamily X Y j d pivot v 0 i).Ix
  let e : (childFamily X Y j d a₀).Ix ≃ ((i : Fin (r + 2)) → I i) :=
    Equiv.cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0)
  let allMajor (w : (i : Fin (r + 2)) → I i) := C * ∏ i, B₀ i (w i)
  let taggedMajor (w : (i : Fin (r + 2)) → I i) :=
    C * ∑ k, ∏ i, if i = k then B₁ i (w i) else B₀ i (w i)
  have bound (u : Pt) (w : (childFamily X Y j d a₀).Ix) :=
    originalColumn_row_le_rootedRequest_products X Y j d pivot v u F hκ hb ht τ tags w
  have hC (u : Pt) : rootedBranchFactor X Y j d pivot v κ b t τ u = C :=
    rootedBranchFactor_eq_zeroAnchor X Y j d pivot v κ b t τ u
  constructor
  · refine ⟨allMajor ∘ e, fun u w => ?_, ?_⟩
    have hraw : row all u w ≤ rootedBranchFactor X Y j d pivot v κ b t τ u *
        ∏ i, rootedRequestMass X Y j d pivot v F κ τ i all u (e w i) := (bound u w).1
    rw [hC] at hraw
    exact hraw.trans (mul_le_mul_right (Finset.prod_le_prod fun i _ => hB₀ i u (e w i)) C)
    · change (∑' w, allMajor (e w)) ≤ _
      rw [e.tsum_eq allMajor]
      change (∑' w : (i : Fin (r + 2)) → I i, C * ∏ i, B₀ i (w i)) ≤ C * ∏ i, U i
      rw [ENNReal.tsum_mul_left, tsum_requestProduct]
      exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hsum₀ i) C
  · refine ⟨taggedMajor ∘ e, fun u w => ?_, ?_⟩
    have hraw : row tagged u w ≤ rootedBranchFactor X Y j d pivot v κ b t τ u *
        ∑ k, ∏ i, rootedRequestMass X Y j d pivot v F κ τ i (fun ts => i = k → tagged ts) u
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

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
