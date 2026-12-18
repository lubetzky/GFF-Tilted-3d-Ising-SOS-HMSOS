-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum

import Mathlib.Tactic

/-! # Outgoing jet weights in the inherited ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_ordinaryBranch_jetOrder {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (α : Fin (q + q + n) → JetLeg) :
    (∑ i, jetWordOrder (α ∘ (a.words i).get)) =
      (jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
        jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)) +
        jetWordOrder (α ∘ Fin.natAdd (q + q)) := by
  simp only [jetWordOrder, Function.comp_apply]
  rw [jetKernelOneStep_sum_occurrences a (fun i => (α i).2.order), Fin.sum_univ_add]
  congr 1
  exact Fin.sum_univ_add (fun i => (α (Fin.castAdd n i)).2.order)

/-- The outgoing jet weight uses the half scale. The contracted shell
powers cancel the corresponding part of the original child powers. -/
theorem item5_ordinaryBranch_jetRatio_le {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (hts : t ≤ s) (external contracted : ℕ) :
    (t ^ external / s ^ (contracted + external)) * s ^ contracted ≤ 1 := by
  rw [pow_add, div_mul_eq_mul_div, mul_comm (t ^ external), mul_div_mul_left _ _ (pow_pos hs _).ne']
  exact (div_le_one (pow_pos hs _)).mpr (pow_le_pow_left₀ ht hts _)

/-- The spatial fixed-label estimate in literal outgoing units. The
positive majorant carries each moved child's radius once, together
with the paired Gram and integrated tree-line costs. -/
theorem item5_ordinaryInheritedBranch_tagged_outputJet_le_of_summable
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
    let Yrel := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let Xanc := {x : Fin (r + 1) → Pt // x root = 0}
    (∀ p i, Summable (A p i)) →
      (∑' u : Yrel × Xanc,
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm u).val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
        if Prod.fst ∘ z = α then
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source j) (Y.source j) mask g g l v
              (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        else 0) ≤
      ∑ p, ENNReal.ofReal
        (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
          ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, ((L i).elim 1 (fun _ => S.radius)) * (∑' y, A p i y)) := by
  intro s t H H' g keep A L Yrel Xanc hA
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let K := t ^ e / s ^ (f + e)
  have hs : 0 < s := S.shell.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have htpos : 0 < t := by rw [ht]; positivity
  have ht_le : t ≤ s := by rw [ht]; linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcancel : K * s ^ f ≤ 1 := item5_ordinaryBranch_jetRatio_le hs htpos.le ht_le e f
  have hspatial := item5_ordinaryInheritedBranch_tagged_fixedLabel_le_of_summable
    X Y hj hh a h mask c k root pivot F tags hκ hτ S α hA
  dsimp only at hspatial
  have heq (z : Fin (q + q + n) → JetLeg × Pt) (hz : Prod.fst ∘ z = α) :
      ENNReal.ofReal K * ENNReal.ofReal
        (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) /
          t ^ jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q))) = 1 := by
    rw [show (∑ i, jetWordOrder (α ∘ (a.words i).get)) = f + e from
      item5_ordinaryBranch_jetOrder a α]
    rw [show jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) = e from
      congrArg (fun u : Fin (q + q + n) → JetLeg => jetWordOrder (u ∘ Fin.natAdd (q + q))) hz]
    rw [← ENNReal.ofReal_mul hK]
    unfold K
    rw [div_mul_div_comm, mul_comm (t ^ e), div_self
      (mul_ne_zero (pow_pos hs _).ne' (pow_pos htpos _).ne'), ENNReal.ofReal_one]
  refine le_trans ?_ (le_trans (mul_le_mul_right hspatial (ENNReal.ofReal K)) ?_)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro u
    dsimp only
    split_ifs with hz
    · rw [← mul_assoc, heq _ hz, one_mul]
    · rw [mul_zero]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    let P := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
    let B i := (L i).elim 1 (fun _ => S.radius)
    let C i := ∑' y, A p i y
    change ENNReal.ofReal K * ENNReal.ofReal (P * ((∏ i, B i) * s ^ f) * ∏ i, C i) ≤
      ENNReal.ofReal (P * ∏ i, B i * C i)
    rw [← ENNReal.ofReal_mul hK, Finset.prod_mul_distrib]
    have hP : 0 ≤ P := by
      unfold P
      have h₁ := S.shell.line_pos.le
      have hΓ := S.shell.gram_pos.le
      positivity
    have hB (i : Fin (r + 1)) : 0 ≤ B i := by
      unfold B
      cases L i <;> simp [S.radius_nonneg]
    have hC (i : Fin (r + 1)) : 0 ≤ C i := tsum_nonneg fun _ => ENNReal.toReal_nonneg
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K * s ^ f) * (P * ((∏ i, B i) * ∏ i, C i)) := by ac_rfl
      _ ≤ 1 * (P * ((∏ i, B i) * ∏ i, C i)) := by
        exact mul_le_mul_of_nonneg_right hcancel
          (mul_nonneg hP (mul_nonneg (Finset.prod_nonneg fun i _ => hB i)
            (Finset.prod_nonneg fun i _ => hC i)))
      _ = _ := one_mul _

end TiltedIsing.Impl.RG.Packet3
