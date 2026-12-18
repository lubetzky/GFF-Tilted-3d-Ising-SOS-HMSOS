-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceProduct

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice
import Mathlib.Tactic

/-! # The primitive covariance estimate on actual ordinary branching rows -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- At a fixed relative configuration the complete signed covariance
birth is summed over the free centers and the line and cofactor choices.
The bound retains the original cutoff at each new-side child and the
selected activity on the child supplying the tag. -/
theorem ordinaryBirthCovariance_cutoff_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    {κ τ c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ + τ)
    (hP : D.item5ShellControl j (P.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history j).2‖ ≤ U) (hUQ : ‖1 + (Q.history j).2‖ ≤ U)
    (hact : ‖1 + (Q.history j).2‖ * d + ‖(Q.history j).2 - (P.history j).2‖ ≤ activity)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j [])
    (hj : j ≠ 0) (hr : 0 < r) (F : Item5Cutoff) (hκ₀ : 0 ≤ κ)
    (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive j
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let H : Hist j := fun i => old.history i.val
    let K : Hist j := fun i => new.history i.val
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let z (x : X) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
      (old.source j) [] (c i)) i (fun i => (α i, 0))).1
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (∑' x : X, ∑ mark : I,
      let addr : Item5CenteredAddress a [] :=
        ⟨fun u => u.elim0, h, z x ∘ Fin.castAdd n, fun i _ => c i, .inr mark⟩
      let l := Prod.fst ∘ z x ∘ Fin.natAdd (q + q)
      let p := Prod.snd ∘ z x ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s p))) *
      (addr.addressChildren (D := D) H K (old.source j) (new.source j) mask
        (old.paired j).value (new.paired j).value l p
        (old.addressRemainder j) (new.addressRemainder j) (old.addressRemainderChange new j)
        ).cutoffMass F (w select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (activity * ((r : ℝ) + (q - r : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
          (∏ i, (L i).elim 1 (fun _ => M * s)))) *
      ∑ p, ∏ i, new.ordinaryPinnedBranchInput new j F κ τ (keep p i)
        a mask c (i + 1) i α (y i).val := by
  intro old new H K s t k I X z α L select keep w
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let J := t ^ e / s ^ (f + e)
  let S := (∏ i, (L i).elim 1 (fun _ => M * s))
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ
  let P₀ := activity * ((r : ℝ) + ((q - r : ℕ) : ℝ) ^ 2) *
    ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r))
  let A := ∑ p, ∏ i, new.ordinaryPinnedBranchInput new j F κ τ (keep p i)
    a mask c (i + 1) i α (y i).val
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have ht₀ : 0 < t := by rw [ht]; positivity
  have ht₁ : t ≤ s := by rw [ht]; linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  have ha : 0 ≤ activity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hS : 0 ≤ S := by
    apply Finset.prod_nonneg
    intro i _
    cases L i <;> simp [hM, hs.le, mul_nonneg]
  have hsum := item5_ordinaryCovarianceBirth_le_relativeProduct old new hj hr a h mask c
    root pivot y F hκ₀ τ tags tag
  have hwick := P.ordinaryBirthCovariance_factor_tsum_le_of_shell Q j hκ hP hQ hPQ hζP hζQ
    hd h₁ hΓ hM hU hUP hUQ hact a mask h root pivot y c hc
  have hcost := item5CenteredLegCost_product L (M * s) s
    (α ∘ Fin.castAdd n ∘ Fin.castAdd q) (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  dsimp only at hcost hwick
  simp only [Function.comp_apply] at hcost
  rw [hcost] at hwick
  have hbase := hsum.trans (mul_le_mul_left hwick A)
  refine le_trans ?_ (le_trans (mul_le_mul_right hbase (ENNReal.ofReal J)) ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    dsimp only
    have hα : Prod.fst ∘ z x = α := by
      funext i
      have hi := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x i
      have he := congrArg (fun v : JetLeg × Pt => v.1) hi
      exact he
    have he : jetWordOrder (Prod.fst ∘ z x ∘ Fin.natAdd (q + q)) = e :=
      congrArg (fun v : Fin (q + q + n) → JetLeg => jetWordOrder (v ∘ Fin.natAdd (q + q))) hα
    have horder : (∑ i, jetWordOrder (α ∘ (a.words i).get)) = f + e :=
      item5_ordinaryBranch_jetOrder a α
    rw [← mul_assoc, ← ENNReal.ofReal_mul hJ, horder, he]
    have hcancel : J * s ^ (f + e) = t ^ e :=
      div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
    rw [← mul_assoc J, hcancel]
  · change ENNReal.ofReal J * ((N * ENNReal.ofReal (P₀ * (S * s ^ f))) * A) ≤
      (N * ENNReal.ofReal (P₀ * S)) * A
    have hpay : ENNReal.ofReal J * ENNReal.ofReal (P₀ * (S * s ^ f)) ≤
        ENNReal.ofReal (P₀ * S) := by
      rw [← ENNReal.ofReal_mul hJ]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (J * s ^ f) * (P₀ * S) := by ac_rfl
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (item5_ordinaryBranch_jetRatio_le hs ht₀.le ht₁ e f) (mul_nonneg hP₀ hS)).trans_eq
          (one_mul _)
    exact (le_of_eq (by ac_rfl :
      ENNReal.ofReal J * ((N * ENNReal.ofReal (P₀ * (S * s ^ f))) * A) =
        (N * (ENNReal.ofReal J * ENNReal.ofReal (P₀ * (S * s ^ f)))) * A)).trans
      (mul_le_mul_left (mul_le_mul_right hpay N) A)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
