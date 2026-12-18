-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorFixedLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorSlice

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchLabelPlacement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import Mathlib.Tactic

/-! # Taylor cutoff at a fixed complete label in outgoing units -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The position sum of an actual inherited row at a fixed complete
label is bounded by the selected regular predecessor and the actual
local or regular siblings. The tag remains at its supplied location. -/
theorem item5_ordinaryInheritedTaylorBranch_tagged_labelPlacement_le_of_mass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hD : D.loc = .taylor) (hh : X.history (j + 1) = Y.history (j + 1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k root : Fin (r + 1))
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let H' : Hist (j + 1) := fun i => Y.history i.val
    let g := (X.paired (j + 1)).value
    let ζ := 1 + KernelChart.z H
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i :=
      fun v : Item5OrdinaryRow => X.inheritedTaylorChild Y (j + 1) F τ (keep p i) k i
        (v.1 + 1) v.2.1 v.2.2.val
    let B (p i : Fin (r + 1)) :=
      let l := α ∘ (a.words i).get
      if mask i l then X.inheritedTaylorLabelSlice Y (j + 1) F κ τ (keep p i) k i _ l else 0
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) k z
        if Prod.fst ∘ z = α then
          ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) mask g g l v
              (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) (X.addressRemainderChange Y (j + 1))).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
        else 0) ≤
      ∑ p, ENNReal.ofReal
        (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
          ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
          ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i) := by
  intro s t H H' g ζ keep A B hζ hA
  let V (p i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
    (if Prod.fst ∘ y.val = α ∘ (a.words i).get then
      X.ordinaryPinnedBranchInput Y (j + 1) F κ τ (keep p i) a mask (fun _ => .regular)
        k i α y.val else 0).toReal
  have hchild (p i : Fin (r + 1)) :
      Summable (V p i) ∧ (∑' y, V p i y) = ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i :=
    X.ordinaryPinnedBranchInput_taylor_activity_of_mass Y (j + 1) hD (Nat.succ_ne_zero j)
      hh hζ F κ τ b hb (keep p i) a mask k i (hdegree i) (pivot i) α (hA p i)
  let ep := item5WickAnchorEquiv a pin root pivot hp
  rw [← ep.symm.tsum_eq]
  have hspatial := item5_ordinaryInheritedTaylorBranch_tagged_fixedLabel_le_of_summable
    X Y (Nat.succ_ne_zero j) hh a h mask k root pivot F tags hκ hτ S α (fun p i => (hchild p i).1)
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let K := t ^ e / s ^ (f + e)
  have hs : 0 < s := S.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have htpos : 0 < t := by rw [ht]; positivity
  have ht_le : t ≤ s := by rw [ht]; linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcancel : K * s ^ f ≤ 1 := item5_ordinaryBranch_jetRatio_le hs htpos.le ht_le e f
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
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm u).val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let O := ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
      ((Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) k z).addressChildren
        (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) mask g g l v
        (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
        (X.addressRemainderChange Y (j + 1))).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
    change (if Prod.fst ∘ z = α then O else 0) ≤ ENNReal.ofReal K *
      (if Prod.fst ∘ z = α then ENNReal.ofReal
        (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) / t ^ jetWordOrder l) * O else 0)
    by_cases hz : Prod.fst ∘ z = α
    · have hk : ENNReal.ofReal K * ENNReal.ofReal
          (s ^ (∑ i, jetWordOrder (α ∘ (a.words i).get)) / t ^ jetWordOrder l) = 1 :=
        heq z hz
      rw [ite_eq_left hz, ite_eq_left hz, ← mul_assoc, hk, one_mul]
    · simp only [hz, ite_false, mul_zero, le_refl]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    let P := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
    let C i := ∑' y, V p i y
    change ENNReal.ofReal K * ENNReal.ofReal (P * s ^ f * ∏ i, C i) ≤
      ENNReal.ofReal (P * ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ * B p i)
    rw [← ENNReal.ofReal_mul hK, ← show ∏ i, C i = _ from Finset.prod_congr rfl (fun i _ => (hchild p i).2)]
    have hP : 0 ≤ P := by unfold P; positivity [S.gram_pos, S.line_pos]
    have hC (i : Fin (r + 1)) : 0 ≤ C i := tsum_nonneg fun _ => ENNReal.toReal_nonneg
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K * s ^ f) * (P * ∏ i, C i) := by ac_rfl
      _ ≤ 1 * (P * ∏ i, C i) := by
        exact mul_le_mul_of_nonneg_right hcancel (mul_nonneg hP (Finset.prod_nonneg fun i _ => hC i))
      _ = _ := one_mul _

end TiltedIsing.Impl.RG.Packet3
