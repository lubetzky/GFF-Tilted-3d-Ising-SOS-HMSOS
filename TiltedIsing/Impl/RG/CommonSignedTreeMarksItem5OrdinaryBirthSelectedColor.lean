-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceChildSlice

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColor
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass
import Mathlib.Tactic

/-! # Summing the complete labels of an ordinary selected-child birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyChildLabelMass emptyBirthRelativeMass
  emptyBirthPredecessorRows emptyBirthSelectedLabelMass ordinaryBirthSelected_childSlice_le_of_mass)

/-- The original selected-child contribution before the outgoing
degree weight, at a fixed channel and complete placement. -/
@[expose] noncomputable def ordinaryBirthSelectedPlacedRow
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j r : ℕ)
    (κ τ : ℝ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    (d : JetKernelOneStepColorDatum (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (h : ChannelIx d.family)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) : ENNReal :=
  let s := infraredScale D.shell (j + 1)
  let t := infraredScale D.shell (j + 2)
  let H : Hist (j + 1) := fun i => X.history i.val
  let K : Hist (j + 1) := fun i => Y.history i.val
  let l := Prod.fst ∘ z ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ z ∘ Fin.natAdd (d.pairs + d.pairs)
  let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
  ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
    (addr.addressChildren (D := D) H K (X.source (j + 1)) (Y.source (j + 1)) d.mask
      (X.paired (j + 1)).value (Y.paired (j + 1)).value l x
      (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
      (X.addressRemainderChange Y (j + 1))).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Sum all positions and complete jet labels at a single channel
of the original selected-child birth. The untouched label arrays
read the two chronological sides in their original order. -/
theorem ordinaryBirthSelectedPlacedRow_labels_le_of_shell
    {D : KernelChart} (P Q : Item5PrimitivePrefix D) (j r : ℕ)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) ((P.replaceBefore Q (j + 1)).paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (d : JetKernelOneStepColorDatum (r + 2))
    (c : Fin (r + 2) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D (j + 1) [])
    (k : Fin (r + 2)) (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (ζ₀ : ℂ) :
    let X := P.replaceBefore Q (j + 1)
    let Y := P.replaceBefore Q (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let K : Hist (j + 1) := fun i => Y.history i.val
    let s := infraredScale D.shell (j + 1)
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select ts
    let V (i : Fin (r + 2)) := if i < k then Y else X
    let B p i :=
      if i = k then emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (keep p i) (c i)
      else emptyChildLabelMass (V i) (V i) j F κ τ b (M * s) (keep p i) (i + 1) i (c i)
    let a := d.family
    let n := d.external
    let q := d.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let g i := sineBranchDegreeWeight b s (a.words i).length
    let C := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - (r + 1)) * (c₁ / s) ^ (r + 1)) * (∏ i, (g i)⁻¹) *
      ∏ i, ‖ζ₀⁻¹ ^ ((a.words i).length / 2)‖
    ζ₀ ≠ 0 → ‖ζ₀‖ ≤ ‖1 + KernelChart.z H‖ → ‖ζ₀‖ ≤ ‖1 + KernelChart.z K‖ →
    (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z H‖ → (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ →
    ‖1 + KernelChart.z H‖ ≤ 97 / 96 →
    (∀ p, Item5OrdinaryRow.mass (emptyBirthPredecessorRows X (j + 1) F τ (keep p k))
      κ b s s < ⊤) →
    (∀ p i, Item5OrdinaryRow.mass
      ((V i).inheritedOrdinaryRegularRows (V i) (j + 1) F τ (keep p i) (i + 1) i) κ b s s < ⊤) →
    (D.loc = .taylor → ∀ p i, Item5OrdinaryRow.mass
      (fun v => (V i).inheritedTaylorChild (V i) (j + 1) F τ (keep p i) (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∀ h : ChannelIx a,
      (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        ordinaryBirthSelectedPlacedRow X Y j r κ τ F select d c k h z.val) ≤
      ENNReal.ofReal C * ∑ p, ∏ i, ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B p i (d.degree i) l else 0 := by
  intro X Y H K s select keep V B a n q pin g C hζ hζH hζK hH hK hmax hmarked hreg htay h
  obtain ⟨root, pivot, hp⟩ := d.retained_pivot_exists pin
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let Labels := Fin (q + q + n) → JetLeg
  let pos (α : Labels) := {z : Z // Prod.fst ∘ z.val = α}
  let row (z : Z) := ordinaryBirthSelectedPlacedRow X Y j r κ τ F select d c k h z.val
  let E i := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
  let U i := ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2))
  let A p i (l : Fin (a.words i).length → JetLeg) :=
    U i * if jetKernelOneStepWordColorMask (d.color i) (E i l) then B p i (d.degree i) (E i l) else 0
  let G := (cΓ * s) ^ (q - (r + 1)) * (c₁ / s) ^ (r + 1)
  let N := ((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a
  let normFactor (ζ : ℂ) i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg₀ i : 0 < g i := by unfold g sineBranchDegreeWeight; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hn (ζ : ℂ) (hmin : ‖ζ₀‖ ≤ ‖ζ‖) i : normFactor ζ i ≤ normFactor ζ₀ i := by
    simp only [normFactor, norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (norm_pos_iff.mpr hζ) hmin) _
  have hU (i : Fin (r + 2)) : 1 ≤ U i := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  have hα (α : Labels) : (∑' z : pos α, row z.val) ≤
      ENNReal.ofReal C * ∑ p, ∏ i, A p i (α ∘ (a.words i).get) := by
    let O i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source (j + 1)) [] (c i)) i (fun u => (α u, 0))).1
    let R i := (O i).elim 1 (fun _ => M * s)
    let input p i := ∑' x : {x : Fin (a.words i).length → Pt // x (pivot i) = 0},
      if hi : i = k then
        emptyBirthRelativeMass X H K (X.source (j + 1)) (Y.source (j + 1)) a d.mask k (c k) α
          (x.val ∘ Fin.cast (congrArg (fun u => (a.words u).length) hi.symm)) F κ τ (keep p k)
      else (V i).ordinaryPinnedBranchInput (V i) (j + 1) F κ τ (keep p i) a d.mask c k i α
        (fun u => (α ((a.words i).get u), x.val u))
    let Zα := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let e : pos α ≃ Zα :=
      { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
        invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hw := ordinaryBirthSelected_label_tsum_le_of_shell P Q (Nat.succ_ne_zero j)
      hκ hτ h₁ hΓ hM hg a h d.mask c hc k root pivot pin hp α F tags tag hH hK hmax
    have hrow : (∑' z : pos α, row z.val) ≤
        (‖N‖ₑ * ENNReal.ofReal (G * ∏ i, R i)) * ∑ p, ∏ i, input p i := by
      rw [← e.symm.tsum_eq (fun z => row z.val)]
      exact hw
    have hR i : 0 ≤ R i := by unfold R; cases O i <;> simp [mul_nonneg hM hs.le]
    have hchild p i : ENNReal.ofReal (g i) * (ENNReal.ofReal (R i) * input p i) ≤
        ENNReal.ofReal (normFactor ζ₀ i) * A p i (α ∘ (a.words i).get) := by
      by_cases hi : i = k
      · subst i
        have hslice := ordinaryBirthSelected_childSlice_le_of_mass X Y j d (c k) k (pivot k)
          α F κ τ b (M * s) hb (mul_nonneg hM hs.le) (keep p k)
          (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hH))
          (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hK))
          (hmax.trans (by norm_num)) (hmarked p)
        have hB : B p k = emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (keep p k) (c k) :=
          ite_eq_left rfl
        simp only [input, Fin.cast_refl, Function.comp_id, A, hB]
        have hnH : ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words k).length / 2)‖ₑ ≤
            ENNReal.ofReal (normFactor ζ₀ k) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hn (1 + KernelChart.z H) hζH k)
        exact hslice.trans (mul_le_mul_left hnH _)
      · let V' := V i
        let H' : Hist (j + 1) := fun u => V'.history u.val
        have hmin : ‖ζ₀‖ ≤ ‖1 + KernelChart.z H'‖ := by
          by_cases hs : i < k
          · simpa only [H', V', V, ite_eq_left hs, K] using hζK
          · simpa only [H', V', V, ite_eq_right hs, H] using hζH
        have hpos : 0 < ‖1 + KernelChart.z H'‖ := (norm_pos_iff.mpr hζ).trans_le hmin
        have hslice := V'.ordinaryBirthCovariance_childSlice_le_of_mass j d c i (hc i)
          pivot α F κ τ b (M * s) hb (mul_nonneg hM hs.le) (keep p i) (norm_pos_iff.mp hpos)
          (hreg p i) (fun ht => htay ht p i)
        let O' := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H'
          (V'.source (j + 1)) [] (c i)) i (fun u => (α u, 0))).1
        have hO : O i = O' := item5_centeredChild_orientation_congr _ _ _ _ i _
          (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
        have hR' : R i = O'.elim 1 (fun _ => M * s) :=
          congrArg (fun l : Option (WickSineLeaf a i) => l.elim 1 (fun _ => M * s)) hO
        have hsib : V'.ordinaryPinnedBranchInput V' (j + 1) F κ τ (keep p i) a d.mask c k i α =
            V'.ordinaryPinnedBranchInput V' (j + 1) F κ τ (keep p i) a d.mask c (i + 1) i α := by
          have hr : i ≠ i + 1 := by
            intro e
            have h₀ : (1 : Fin (r + 2)) ≠ 0 := by
              intro hzero
              have hv := congrArg Fin.val hzero
              rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
              omega
            exact h₀ (add_left_cancel (e.symm.trans (add_zero i).symm))
          funext y
          simp only [Item5PrimitivePrefix.ordinaryPinnedBranchInput,
            Item5PrimitivePrefix.ordinaryInheritedChildMass, hi, hr, ite_false, ite_self]
        have hinput : input p i = ∑' x : {x : Fin (a.words i).length → Pt // x (pivot i) = 0},
            V'.ordinaryPinnedBranchInput V' (j + 1) F κ τ (keep p i) a d.mask c (i + 1) i α
              (fun u => (α ((a.words i).get u), x.val u)) := by
          unfold input
          apply tsum_congr
          intro x
          rw [dite_eq_right hi]
          exact congrFun hsib _
        have hb : B p i = emptyChildLabelMass V' V' j F κ τ b (M * s) (keep p i)
            (i + 1) i (c i) := ite_eq_right hi
        have hnV : ‖(1 + KernelChart.z H')⁻¹ ^ ((a.words i).length / 2)‖ₑ ≤
            ENNReal.ofReal (normFactor ζ₀ i) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hn (1 + KernelChart.z H') hmin i)
        rw [hinput, hR']
        unfold A
        rw [hb]
        refine hslice.trans (mul_le_mul' hnV ?_)
        exact (one_mul _).ge.trans (mul_le_mul_left (hU i) _)
    exact hrow.trans (weighted_label_product_le N G g (normFactor ζ₀) R input
      (fun p i => A p i (α ∘ (a.words i).get)) hG hg₀
      (fun i => norm_nonneg _) hR hchild)
  change (∑' z : Z, row z) ≤ _
  rw [← ENNReal.tsum_fiberwise row (fun z => Prod.fst ∘ z.val), tsum_fintype]
  refine (Finset.sum_le_sum fun α _ => hα α).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  refine (wickCompleteLabels_sum_product a (A p)).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  unfold A
  rw [← Finset.mul_sum]
  exact congrArg (U i * ·) ((E i).sum_comp (fun l =>
    if jetKernelOneStepWordColorMask (d.color i) l then B p i (d.degree i) l else 0))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
