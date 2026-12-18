-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage
import Mathlib.Tactic

/-! # Spatial summation of a tagged fixed-label ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem cutoffMass_allSegments_lt_top (D : KernelChart) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (A : Item5AddressFamily) (F : Item5Cutoff) :
    A.cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) < ⊤ := by
  unfold Item5AddressFamily.cutoffMass
  apply ENNReal.sum_lt_top.mpr
  intro i _
  apply ENNReal.mul_lt_top
  · exact enorm_lt_top
  · unfold Item5AddressFamily.allSegmentsWeight
    split_ifs <;> simp

private theorem ordinaryPinnedBranchInput_lt_top {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (α : Fin (q + q + n) → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt) :
    X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y < ⊤ := by
  unfold Item5PrimitivePrefix.ordinaryPinnedBranchInput
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  unfold Item5PrimitivePrefix.ordinaryInheritedChildMass
  dsimp only
  have hR : (if c i = .regular ∧ mask i (fun v =>
      ((item5CentresForChild a i α y) ((a.words i).get v)).1) then
    ‖(1 + KernelChart.z (fun k' : Fin (j + 1) => X.history k'.val))⁻¹ ^
      ((a.words i).length / 2)‖ₑ else 0) < ⊤ := by split_ifs <;> simp
  have hw : Item5AddressFamily.allSegmentsWeight D τ keep [some j] [] [] < ⊤ := by
    unfold Item5AddressFamily.allSegmentsWeight
    split_ifs <;> simp
  split
  · exact ENNReal.mul_lt_top hR (cutoffMass_allSegments_lt_top _ _ _ _ _)
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top enorm_lt_top hw,
      ENNReal.mul_lt_top hR (cutoffMass_allSegments_lt_top _ _ _ _ _)⟩

/-- Sum the actual tagged cutoff at one complete ordinary Wick label.
The two choices of tag remain separate inside the spatial sum.
Each moved child pays its radius once, and the jet power is the sum
over the original contracted slots. The summability input is on the
explicit pinned functions. -/
theorem item5_ordinaryInheritedBranch_tagged_fixedLabel_le_of_summable
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hj : j ≠ 0) (hh : X.history j = Y.history j)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (S : SineBranchShellControl (X.paired j) (κ + τ) (infraredScale D.shell j) c₁ cΓ M)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let Yrel := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let Xanc := {x : Fin (r + 1) → Pt // x root = 0}
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let g := (X.paired j).value
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A (p i : Fin (r + 1))
        (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
      (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
        X.ordinaryPinnedBranchInput Y j F κ τ (keep p i) a mask c k i α y.val else 0).toReal
    let L i := (item5CenteredChild a mask
      ((Item5CenteredState.localState D).component H (X.source j) [] (c i)) i (fun j => (α j, 0))).1
    let B (k : Fin q) := Fin.castAdd n (Fin.castAdd q k)
    let W (k : Fin q) := Fin.castAdd n (Fin.natAdd q k)
    let factor :=
      ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
        ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
        ((∏ i, (L i).elim 1 (fun _ => S.radius)) *
          s ^ (jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)))
    let row (p : Yrel × Xanc) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm p).val
      let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
      let order := ∑ i, jetWordOrder (α ∘ (a.words i).get)
      if Prod.fst ∘ z = α then
        ENNReal.ofReal (s ^ order / t ^ jetWordOrder l) *
          (ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source j) (Y.source j) mask g g l v
              (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags)))
      else 0
    (∀ p i, Summable (A p i)) →
      (∑' u, row u) ≤ ∑ p, ENNReal.ofReal (factor * ∏ i, ∑' y, A p i y) := by
  intro s t Yrel Xanc H H' g keep A L B W factor row hA
  let lc k := item5CenteredLegCost S.radius s (wickSineAxis L (B k)) (α (B k))
  let rc k := item5CenteredLegCost S.radius s (wickSineAxis L (W k)) (α (W k))
  let C (p : Fin (r + 1)) (v : Yrel × Xanc) : ℝ :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm v).val
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    if Prod.fst ∘ z = α then
      (∏ i, A p i (v.1 i)) *
        (‖addr.wickFactor (D := D) H H' (X.source j) (Y.source j) mask g g
          (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) (Prod.snd ∘ z ∘ Fin.natAdd (q + q))‖ *
          ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
    else 0
  have hpos (p : Fin (r + 1)) (v : Yrel × Xanc) : 0 ≤ C p v := by
    dsimp only [C]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
    · exact le_rfl
  have hpoint : ∀ v, row v ≤ ∑ p, ENNReal.ofReal (C p v) := by
    rintro ⟨y, x⟩
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    by_cases ha : Prod.fst ∘ z = α
    · have ht := item5_ordinaryInheritedBranch_tagged_le_relativeProduct X Y hj hh a h mask c k root
        pivot y x F (τ := τ) hκ tags
      dsimp only at ht
      have horder := congrArg (fun l : Fin (q + q + n) → JetLeg =>
        ∑ i, jetWordOrder (l ∘ (a.words i).get)) ha
      rw [horder] at ht
      have hf (i : Fin (r + 1)) : Prod.fst ∘ (y i).val = α ∘ (a.words i).get := by
        funext j
        exact (congrArg Prod.fst (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x i j)).symm.trans
          (congrFun ha _)
      have hB (p i : Fin (r + 1)) : ENNReal.ofReal (A p i (y i)) =
          X.ordinaryPinnedBranchInput Y j F κ τ (keep p i) a mask c k i α (y i).val := by
        simp only [A, hf, ite_true]
        exact ENNReal.ofReal_toReal
          (ordinaryPinnedBranchInput_lt_top X Y j F κ τ (keep p i) a mask c k i α (y i).val).ne
      change (if Prod.fst ∘ z = α then _ else 0) ≤ _
      rw [ite_eq_left ha]
      refine ht.trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
      let wick := addr.wickFactor (D := D) H H' (X.source j) (Y.source j) mask g g
        (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) (Prod.snd ∘ z ∘ Fin.natAdd (q + q))
      let E (v : Fin h.1.val.toList.length) := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) v).1 (wickLineSites h.2.val (Prod.snd ∘ z) v).2)
      have hC : C p (y, x) = (∏ i, A p i (y i)) * (‖wick‖ * ∏ v, E v) := by
        change (if Prod.fst ∘ z = α then _ else 0) = _
        rw [ite_eq_left ha]
      have hchildren : ENNReal.ofReal (∏ i, A p i (y i)) =
          ∏ i, X.ordinaryPinnedBranchInput Y j F κ τ (keep p i) a mask c k i α (y i).val := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.prod_congr rfl fun i _ => hB p i
      have hlines : ENNReal.ofReal (∏ v, E v) = ∏ v, ENNReal.ofReal (E v) :=
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)
      rw [hC, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (norm_nonneg _), hchildren, hlines, ofReal_norm]
      change (‖wick‖ₑ * ∏ v, ENNReal.ofReal (E v)) *
        (∏ i, X.ordinaryPinnedBranchInput Y j F κ τ (keep p i) a mask c k i
          (Prod.fst ∘ z) (y i).val) = _
      rw [ha]
      ac_rfl
    · change (if Prod.fst ∘ z = α then _ else 0) ≤ _
      rw [ite_eq_right ha]
      exact zero_le
  refine (ENNReal.tsum_le_tsum hpoint).trans ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_le_sum
  intro p _
  obtain ⟨hC, hbound⟩ := item5_ordinaryInheritedBranch_spatial_le (D := D) a h c k H H' (X.source j)
    (Y.source j) mask S hκ hτ α root pivot (A p) (fun _ _ => ENNReal.toReal_nonneg) (hA p)
  rw [← ENNReal.ofReal_tsum_of_nonneg (hpos p) hC]
  refine ENNReal.ofReal_le_ofReal (hbound.trans_eq ?_)
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖
  let R := (cΓ * s) ^ (q - r)
  let Q := (∏ k, lc (contractionResidualBlack h.2.val k)) *
    ∏ k, rc (contractionResidualWhite h.2.val k)
  let tree (k : Fin h.1.val.toList.length) :=
    lc (jetKernelOneStepHistoryBlackEmbedding h.2.val k) *
      rc (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
  let J := ∏ k : Fin h.1.val.toList.length,
    (c₁ / s) * lc (jetKernelOneStepHistoryBlackEmbedding h.2.val k) *
      rc (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
  let U := ∏ i, ∑' y, A p i y
  have htrees := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hJ : J = (c₁ / s) ^ r * ∏ k, tree k := by
    simp only [J, tree, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, htrees, mul_assoc]
  have hslots : (∏ k, tree k) * Q = (∏ k, lc k) * ∏ k, rc k :=
    wickHistory_slotFactor_product h.2.val (contractionHistory_le h.2.val) lc rc
  have hjets : (∏ k, lc k) * ∏ k, rc k =
      (∏ i, (L i).elim 1 (fun _ => S.radius)) *
        s ^ (jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)) :=
    item5CenteredLegCost_product L S.radius s (α ∘ B) (α ∘ W)
  change N * (R * Q * U * J) = factor * U
  rw [hJ]
  calc
    _ = N * (R * (c₁ / s) ^ r) * ((∏ k, tree k) * Q) * U := by ac_rfl
    _ = _ := by rw [hslots, hjets]

end TiltedIsing.Impl.RG.Packet3
