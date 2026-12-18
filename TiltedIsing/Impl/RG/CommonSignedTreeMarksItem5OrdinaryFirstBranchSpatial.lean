-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchRelative
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PlainFixedLabelSpatial

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentRows
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorFixedLabel
import Mathlib.Tactic

/-! # Field-pinned spatial sum at the first ordinary shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum the actual tagged cutoff at one complete ordinary Wick label.
Each choice of tag remains separate inside the spatial sum.
The plain line and residual powers use the original contracted slots.
The summability input is on the explicit pinned functions. -/
theorem item5_ordinaryInitialBranch_tagged_fixedLabel_le_of_summable
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r q n : ℕ}
    (hz₀ : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (root : Fin (r + 1))
    (sibling : Fin (r + 1) → Fin (r + 1)) (hsibling : ∀ i, i ≠ sibling i)
    (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (S : JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let Yrel := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let Xanc := {x : Fin (r + 1) → Pt // x root = 0}
    let H : Hist 0 := fun i => X.history i.val
    let g := (X.paired 0).value
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A (p i : Fin (r + 1))
        (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
      (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
        X.ordinaryPinnedBranchInput X 0 F κ τ (keep p i) a mask (fun _ => .regular) (sibling i) i α y.val else 0).toReal
    let B (k : Fin q) := Fin.castAdd n (Fin.castAdd q k)
    let W (k : Fin q) := Fin.castAdd n (Fin.natAdd q k)
    let factor :=
      ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
        ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
        s ^ (jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W))
    let row (p : Yrel × Xanc) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm p).val
      let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
      let addr : Item5CenteredUnmarkedAddress a [] :=
        ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
      let order := ∑ i, jetWordOrder (α ∘ (a.words i).get)
      if Prod.fst ∘ z = α then
        ENNReal.ofReal (s ^ order / t ^ jetWordOrder l) *
          (ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H (X.source 0) mask g l v (X.addressRemainder 0)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags)))
      else 0
    (∀ p i, Summable (A p i)) →
      (∑' u, row u) ≤ ∑ p, ENNReal.ofReal (factor * ∏ i, ∑' y, A p i y) := by
  intro s t Yrel Xanc H g keep A B W factor row hA
  let lc k := s ^ (α (B k)).2.order
  let rc k := s ^ (α (W k)).2.order
  let C (p : Fin (r + 1)) (v : Yrel × Xanc) : ℝ :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm v).val
    let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) root z
    if Prod.fst ∘ z = α then
      (∏ i, A p i (v.1 i)) *
        (‖addr.wickFactor (D := D) H H (X.source 0) (X.source 0) mask g g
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
    · have ht := item5_ordinaryInitialBranch_tagged_le_relativeProduct X hz₀ a h mask root
        sibling hsibling pivot y x F (τ := τ) hκ tags
      dsimp only at ht
      have horder := congrArg (fun l : Fin (q + q + n) → JetLeg =>
        ∑ i, jetWordOrder (l ∘ (a.words i).get)) ha
      rw [horder] at ht
      have hf (i : Fin (r + 1)) : Prod.fst ∘ (y i).val = α ∘ (a.words i).get := by
        funext j
        exact (congrArg Prod.fst (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x i j)).symm.trans
          (congrFun ha _)
      have hB (p i : Fin (r + 1)) : ENNReal.ofReal (A p i (y i)) =
          X.ordinaryPinnedBranchInput X 0 F κ τ (keep p i) a mask (fun _ => .regular) (sibling i) i α (y i).val := by
        simp only [A, hf, ite_true]
        exact ENNReal.ofReal_toReal
          (ordinaryPinnedBranchInput_lt_top X X 0 F κ τ (keep p i) a mask
            (fun _ => .regular) (sibling i) i α (y i).val).ne
      change (if Prod.fst ∘ z = α then _ else 0) ≤ _
      rw [ite_eq_left ha]
      refine ht.trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      let addr : Item5CenteredUnmarkedAddress a [] :=
        ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
      let wick := addr.wickFactor (D := D) H (X.source 0) mask g
        (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) (Prod.snd ∘ z ∘ Fin.natAdd (q + q))
      let E (v : Fin h.1.val.toList.length) := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) v).1 (wickLineSites h.2.val (Prod.snd ∘ z) v).2)
      have hC : C p (y, x) = (∏ i, A p i (y i)) * (‖wick‖ * ∏ v, E v) := by
        change (if Prod.fst ∘ z = α then _ else 0) = _
        rw [ite_eq_left ha]
        have hw : (Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) root z).wickFactor
            (D := D) H H (X.source 0) (X.source 0) mask g g (Prod.fst ∘ z ∘ Fin.natAdd (q + q))
              (Prod.snd ∘ z ∘ Fin.natAdd (q + q)) = wick :=
          (addr.wickFactor_eq_ordinaryInherited H (X.source 0) mask g _ _ root).symm
        exact congrArg (fun w : ℂ => (∏ i, A p i (y i)) * (‖w‖ * ∏ v, E v)) hw
      have hchildren : ENNReal.ofReal (∏ i, A p i (y i)) =
          ∏ i, X.ordinaryPinnedBranchInput X 0 F κ τ (keep p i) a mask (fun _ => .regular) (sibling i) i α (y i).val := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.prod_congr rfl fun i _ => hB p i
      have hlines : ENNReal.ofReal (∏ v, E v) = ∏ v, ENNReal.ofReal (E v) :=
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)
      rw [hC, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (norm_nonneg _), hchildren, hlines, ofReal_norm]
      change (‖wick‖ₑ * ∏ v, ENNReal.ofReal (E v)) *
        (∏ i, X.ordinaryPinnedBranchInput X 0 F κ τ (keep p i) a mask (fun _ => .regular) (sibling i) i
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
  let K (u : Yrel × Xanc) : ℝ :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm u).val
    let cov : Matrix (Fin q) (Fin q) ℂ := fun i m => g (α (B i), (z (B i)).2)
      (α (W m), (z (W m)).2)
    (∏ i, A p i (u.1 i)) * (‖renormalizedVertexBBFChannel a cov h.1.val h.2.val‖ *
      ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) i).1
        (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
  let N₀ := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖
  have hdom (u : Yrel × Xanc) : C p u ≤ N₀ * K u := by
    obtain ⟨y, x⟩ := u
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) root z
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    change (if Prod.fst ∘ z = α then _ else 0) ≤ _
    split_ifs with hz
    · have hocc : jetKernelOneStepOccurrences addr.2.2.1 l v = z := by
        funext t
        refine Fin.addCases (fun i => ?_) (fun i => ?_) t
        · simp [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt]
        · simp [jetKernelOneStepOccurrences, l, v]
      have hw := addr.wickFactor_ordinary_inherited_eq_channel (D := D) H H (X.source 0) (X.source 0)
        mask g g l v root rfl
      dsimp only at hw
      rw [hocc] at hw
      have hcov :
          item5CenteredCovariance g
            (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
              (X.source 0) [] (addr.2.2.2.1 i (Finset.mem_univ i))) i z).1) z =
            (fun i m => g (α (B i), (z (B i)).2) (α (W m), (z (W m)).2)) := by
        have haxis (i : Fin (r + 1)) :
            (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
              (X.source 0) [] (addr.2.2.2.1 i (Finset.mem_univ i))) i z).1 = none := rfl
        funext i m
        simp only [item5CenteredCovariance, wickSineAxis, haxis, Option.bind_none]
        have hl (k : Fin (q + q + n)) : (z k).1 = α k := congrFun hz k
        simpa only [B, W, ← hl, Prod.eta] using (show sineWickCovariance g none none (z (B i)) (z (W m)) =
          g (z (B i)) (z (W m)) by
            simp [sineWickCovariance, sineWickWeight, sineWickSite])
      change (∏ i, A p i (y i)) * (‖addr.wickFactor (D := D) H H (X.source 0) (X.source 0)
        mask g g l v‖ * _) ≤ _
      simp only [hw, hcov, norm_mul, K, N₀]
      exact le_of_eq (by ac_rfl)
    · dsimp only [K, N₀]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg
        (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)))
  obtain ⟨hK, hbound⟩ := wickHistory_plainFixedLabel_spatial_le S (add_nonneg hκ hτ) a h root pivot
    (α ∘ B) (α ∘ W) (A p) (fun i => ∑' y, A p i y)
    (fun _ _ => ENNReal.toReal_nonneg) (hA p) (fun _ => le_rfl)
  have hK' : Summable K := hK
  have hC : Summable (C p) := (hK'.mul_left N₀).of_nonneg_of_le (hpos p) hdom
  rw [← ENNReal.ofReal_tsum_of_nonneg (hpos p) hC]
  apply ENNReal.ofReal_le_ofReal
  have hsum := hC.tsum_le_tsum hdom (hK'.mul_left N₀)
  rw [tsum_mul_left] at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq ?_)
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
      s ^ (jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)) := by
    simp only [lc, rc, jetWordOrder, Function.comp_apply, Finset.prod_pow_eq_pow_sum, pow_add]
  change N * (R * Q * U * J) = factor * U
  rw [hJ]
  calc
    _ = N * (R * (c₁ / s) ^ r) * ((∏ k, tree k) * Q) * U := by ac_rfl
    _ = _ := by rw [hslots, hjets]

end TiltedIsing.Impl.RG.Packet3
