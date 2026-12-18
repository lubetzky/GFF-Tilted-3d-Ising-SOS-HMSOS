-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchMixedLabel

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass
import Mathlib.Tactic

/-! # Summing complete labels in the inherited sine branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Every complete-label activity entering the canonical sum is nonnegative. -/
theorem item5_inheritedSineLabelSlice_nonneg {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ R : ℝ) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) {r : ℕ} (k i : Fin r) (c : Item5InputComponent)
    (n : ℕ) (l : Fin n → JetLeg) :
    0 ≤ X.inheritedSineLabelSlice Y j F κ τ R keep k i c n l := by
  unfold Item5PrimitivePrefix.inheritedSineLabelSlice
  split
  · rcases n with _ | _ | n
    · exact le_rfl
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  · split
    · cases c <;> simp only [Item5InputComponent.oldUnitLabelSlice]
      · exact le_rfl
      · exact wickChildLabelBudget_nonneg _ _ _ _
      · exact mul_nonneg hR (by unfold wickSineSlopeLabelSlice; split_ifs <;> positivity)
      · exact mul_nonneg hR (by unfold wickSineSlopeLabelSlice; split_ifs <;> positivity)
      · exact wickChildLabelBudget_nonneg _ _ _ _
    · exact le_rfl

/-- Sum the complete pinned placement over all labels. The canonical
product of complete child-label slices has one factor per original
child and keeps the selected tag index outside the product. -/
theorem item5_ordinaryInheritedSineBranch_tagged_labels_le_of_regularMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) (pin : Fin n)
    (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) (infraredScale D.shell (j + 1)) c₁ cΓ M) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let H' : Hist (j + 1) := fun i => Y.history i.val
    let g := (X.paired (j + 1)).value
    let ζ := 1 + KernelChart.z H
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i := X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
    let B (p i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg) :=
      if mask i l then X.inheritedSineLabelSlice Y j F κ τ S.radius (keep p i) k i (c i) _ l else 0
    let V := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) * ∏ i, ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let z := u.val
        let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
        let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
        let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
        ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
          (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) mask g g l v
            (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
            (X.addressRemainderChange Y (j + 1))).cutoffMass
              F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ∑ p, ENNReal.ofReal (V * ∏ i, ∑ l, B p i l) := by
  intro s t H H' g ζ keep A B V hζ hA
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let L := Fin (q + q + n) → JetLeg
  let row (u : Z) :=
    let z := u.val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
      (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) mask g g l v
        (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
        (X.addressRemainderChange Y (j + 1))).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
  let C (α : L) (p : Fin (r + 1)) := ∏ i, B p i (fun j => α ((a.words i).get j))
  have hB p i l : 0 ≤ B p i l := by
    unfold B
    split_ifs
    · exact item5_inheritedSineLabelSlice_nonneg X Y j F κ τ S.radius S.radius_nonneg _ k i (c i) _ l
    · exact le_rfl
  have hV : 0 ≤ V := by unfold V; positivity [S.shell.gram_pos, S.shell.line_pos, S.shell.scale_pos]
  have hα (α : L) :
      (∑' z : Z, if Prod.fst ∘ z.val = α then row z else 0) ≤
        ∑ p, ENNReal.ofReal (V * C α p) := by
    have hh := item5_ordinaryInheritedSineBranch_tagged_labelPlacement_le_of_regularMass X Y
      hD hh a h mask c k root hdegree pivot pin hp F tags hκ hτ hb S α hζ hA
    refine hh.trans_eq ?_
    apply Finset.sum_congr rfl
    intro p _
    let G := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)
    let N i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
    change ENNReal.ofReal (G * ∏ i, N i * B p i (fun v => α ((a.words i).get v))) =
      ENNReal.ofReal ((G * ∏ i, N i) * C α p)
    simp only [C, Finset.prod_mul_distrib, mul_assoc]
  calc
    (∑' z : Z, row z) = ∑' z : Z, ∑ α : L, if Prod.fst ∘ z.val = α then row z else 0 := by
      apply tsum_congr
      intro z
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    _ = ∑ α : L, ∑' z : Z, if Prod.fst ∘ z.val = α then row z else 0 :=
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ α : L, ∑ p, ENNReal.ofReal (V * C α p) := Finset.sum_le_sum fun α _ => hα α
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
        mul_nonneg hV (Finset.prod_nonneg fun i _ => hB p i _)), ← Finset.mul_sum]
      apply congrArg (fun t => ENNReal.ofReal (V * t))
      exact wickCompleteLabels_sum_product a (B p)

end TiltedIsing.Impl.RG.Packet3
