-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceChildSlice

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass
import Mathlib.Tactic

/-! # Ordinary covariance births at a canonical color -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyChildLabelMass)

private theorem weighted_label_product_le
    {I T : Type*} [Fintype I] [Fintype T] (N : ℂ) (P : ℝ)
    (g Q S : I → ℝ) (input A : T → I → ENNReal)
    (hP : 0 ≤ P) (hg : ∀ i, 0 < g i) (hQ : ∀ i, 0 ≤ Q i) (hS : ∀ i, 0 ≤ S i)
    (h : ∀ p i, ENNReal.ofReal (g i) * (ENNReal.ofReal (S i) * input p i) ≤
      ENNReal.ofReal (Q i) * A p i) :
    (‖N‖ₑ * ENNReal.ofReal (P * ∏ i, S i)) * (∑ p, ∏ i, input p i) ≤
      ENNReal.ofReal (‖N‖ * P * (∏ i, (g i)⁻¹) * ∏ i, Q i) * ∑ p, ∏ i, A p i := by
  have hgInv : 0 ≤ ∏ i, (g i)⁻¹ := Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hg i).le
  have hchild p i :
      ENNReal.ofReal (S i) * input p i ≤
        (ENNReal.ofReal (g i))⁻¹ * (ENNReal.ofReal (Q i) * A p i) := by
    have hg₀ : ENNReal.ofReal (g i) ≠ 0 := by simp [hg i]
    calc
      _ = (ENNReal.ofReal (g i))⁻¹ * (ENNReal.ofReal (g i) * (ENNReal.ofReal (S i) * input p i)) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (g i))⁻¹,
          ENNReal.mul_inv_cancel hg₀ (by simp), one_mul]
      _ ≤ _ := mul_le_mul_right (h p i) _
  rw [ENNReal.ofReal_mul hP, ENNReal.ofReal_prod_of_nonneg (fun i _ => hS i),
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (norm_nonneg N) hP) hgInv),
    ENNReal.ofReal_mul (mul_nonneg (norm_nonneg N) hP), ENNReal.ofReal_mul (norm_nonneg N), ofReal_norm,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hg i).le),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hQ i)]
  simp only [ENNReal.ofReal_inv_of_pos (hg _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  calc
    _ = (‖N‖ₑ * ENNReal.ofReal P) * ∏ i, ENNReal.ofReal (S i) * input p i := by
      rw [Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ (‖N‖ₑ * ENNReal.ofReal P) *
        ∏ i, (ENNReal.ofReal (g i))⁻¹ * (ENNReal.ofReal (Q i) * A p i) :=
      mul_le_mul_right (Finset.prod_le_prod fun i _ => hchild p i) _
    _ = _ := by simp only [Finset.prod_mul_distrib]; ac_rfl

/-- The retained-pinned ordinary covariance row at a complete geometry,
summed over the line and cofactor choices. -/
@[expose] noncomputable def ordinaryCovariancePlacedRow
    {D : KernelChart} (old new : Item5PrimitivePrefix D) (j r : ℕ)
    (κ τ : ℝ) (F : Item5Cutoff) (select : List (Option ℕ) → Prop)
    (W : JetKernelOneStepColorDatum (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (h : ChannelIx W.family) (z : Fin (W.pairs + W.pairs + W.external) → JetLeg × Pt) : ENNReal :=
  let s := infraredScale D.shell (j + 1)
  let t := infraredScale D.shell (j + 2)
  let H : Hist (j + 1) := fun i => old.history i.val
  let K : Hist (j + 1) := fun i => new.history i.val
  let n := W.external
  let q := W.pairs
  ∑ mark : Fin h.1.val.toList.length ⊕
    (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)),
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredAddress W.family [] :=
      ⟨fun i => i.elim0, h, z ∘ Fin.castAdd n, fun i _ => c i, .inr mark⟩
    ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (addr.addressChildren (D := D) H K (old.source (j + 1)) (new.source (j + 1)) W.mask
        (old.paired (j + 1)).value (new.paired (j + 1)).value l x
        (old.addressRemainder (j + 1)) (new.addressRemainder (j + 1))
        (old.addressRemainderChange new (j + 1))).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ select)

/-- Sum all complete jet labels and pinned positions at a single Wick
channel. Every child uses the new chronological cursor. The right side
keeps the separate child weights and the selected tag position for the
subsequent channel and color sum. -/
theorem ordinaryCovariancePlacedRow_labels_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j r : ℕ)
    {κ τ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hb : 0 < b)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history (j + 1)).2‖ ≤ U) (hUQ : ‖1 + (Q.history (j + 1)).2‖ ≤ U)
    (hact : ‖1 + (Q.history (j + 1)).2‖ * d + ‖(Q.history (j + 1)).2 - (P.history (j + 1)).2‖ ≤ activity)
    (W : JetKernelOneStepColorDatum (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (hc : ∀ i, c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
    let _H : Hist (j + 1) := fun i => old.history i.val
    let K : Hist (j + 1) := fun i => new.history i.val
    let s := infraredScale D.shell (j + 1)
    let _t := infraredScale D.shell (j + 2)
    let n := W.external
    let q := W.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) W.nonconstant⟩
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select ts
    let B (p i : Fin (r + 2)) := emptyChildLabelMass new new j F κ τ b (M * s) (keep p i)
      (i + 1) i (c i)
    (∀ p i, Item5OrdinaryRow.mass
      (new.inheritedOrdinaryRegularRows new (j + 1) F τ (keep p i) (i + 1) i) κ b s s < ⊤) →
    (D.loc = .taylor → ∀ p i, Item5OrdinaryRow.mass
      (fun v => new.inheritedTaylorChild new (j + 1) F τ (keep p i) (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    let a := W.family
    let ζ := 1 + KernelChart.z K
    let g i := sineBranchDegreeWeight b s (a.words i).length
    let Q₀ i := ‖ζ⁻¹ ^ ((a.words i).length / 2)‖
    let G := (U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (q - (r + 1))
    let price := activity * (((r + 1 : ℕ) : ℝ) + (q - (r + 1) : ℕ) ^ 2)
    let C := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      (price * G) * (∏ i, (g i)⁻¹) * ∏ i, Q₀ i
    let D₀ := ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B p i (W.degree i) l else 0
    ∀ h : ChannelIx W.family,
      (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        ordinaryCovariancePlacedRow old new j r κ τ F select W c h z.val) ≤ ENNReal.ofReal C * D₀ := by
  intro old new H K s t n q pin select keep B hreg htay a ζ g Q₀ G price C D₀ h
  obtain ⟨root, pivot, hp⟩ := W.retained_pivot_exists pin
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let Labels := Fin (q + q + n) → JetLeg
  let pos (α : Labels) := {z : Z // Prod.fst ∘ z.val = α}
  let r₀ (z : Z) := ordinaryCovariancePlacedRow old new j r κ τ F select W c h z.val
  have hζ : ζ = 1 + (Q.history (j + 1)).2 := by
    change 1 + (if j + 1 < j + 2 then Q.history (j + 1) else P.history (j + 1)).2 = _
    rw [ite_eq_left (Nat.lt_succ_self _)]
  let E i := Equiv.arrowCongr (finCongr (W.length i)) (Equiv.refl JetLeg)
  let A p i (l : Fin (a.words i).length → JetLeg) :=
    if jetKernelOneStepWordColorMask (W.color i) (E i l) then B p i (W.degree i) (E i l) else 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hact₀ : 0 ≤ activity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hg i : 0 < g i := by unfold g sineBranchDegreeWeight; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hprice : 0 ≤ price := by unfold price; positivity
  have hα (α : Labels) :
      (∑' z : pos α, r₀ z.val) ≤
        ENNReal.ofReal C * ∑ p, ∏ i, A p i (α ∘ (a.words i).get) := by
    let N := ((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a
    let O i := (item5CenteredChild a W.mask ((Item5CenteredState.localState D).component H
      (old.source (j + 1)) [] (c i)) i (fun v => (α v, 0))).1
    let O' i := (item5CenteredChild a W.mask ((Item5CenteredState.localState D).component K
      (new.source (j + 1)) [] (c i)) i (fun v => (α v, 0))).1
    let S i := (O i).elim 1 (fun _ => M * s)
    let input p i := ∑' x : {x : Fin (a.words i).length → Pt // x (pivot i) = 0},
      new.ordinaryPinnedBranchInput new (j + 1) F κ τ (keep p i) a W.mask c (i + 1) i α
        (fun v => (α ((a.words i).get v), x.val v))
    let Zα := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let e : pos α ≃ Zα :=
      { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
        invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hw := P.ordinaryBirthCovariance_label_tsum_le_of_shell Q (j + 1) (add_nonneg hκ hτ)
      hP hQ hPQ hζP hζQ hd h₁ hΓ.le hM hU hUP hUQ hact a W.mask h root pivot pin hp
      α c hc (Nat.succ_ne_zero j) (Nat.succ_pos r) F hκ tags tag
    have hrow : (∑' z : pos α, r₀ z.val) ≤
        (‖N‖ₑ * ENNReal.ofReal (price * G * ∏ i, S i)) * ∑ p, ∏ i, input p i := by
      rw [← e.symm.tsum_eq (fun z => r₀ z.val)]
      exact hw
    have hS i : 0 ≤ S i := by unfold S; cases O i <;> simp [mul_nonneg hM hs.le]
    have hO i : O i = O' i :=
      item5_centeredChild_orientation_congr _ _ _ _ i _
        (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
    have hchild p i :
        ENNReal.ofReal (g i) * (ENNReal.ofReal (S i) * input p i) ≤
          ENNReal.ofReal (Q₀ i) * A p i (α ∘ (a.words i).get) := by
      have h := new.ordinaryBirthCovariance_childSlice_le_of_mass j W c i (hc i) pivot
        α F κ τ b (M * s) hb (mul_nonneg hM hs.le) (keep p i)
        (hζ.trans_ne hζQ) (hreg p i) (fun ht => htay ht p i)
      have hS' : S i = (O' i).elim 1 (fun _ => M * s) :=
        congrArg (fun v : Option (WickSineLeaf a i) => v.elim 1 (fun _ => M * s)) (hO i)
      rw [hS', ofReal_norm]
      exact h
    exact hrow.trans (weighted_label_product_le N (price * G) g Q₀ S input
      (fun p i => A p i (α ∘ (a.words i).get)) (mul_nonneg hprice hG) hg
      (fun i => norm_nonneg _) hS hchild)
  change (∑' z : Z, r₀ z) ≤ ENNReal.ofReal C * D₀
  rw [← ENNReal.tsum_fiberwise r₀ (fun z => Prod.fst ∘ z.val), tsum_fintype]
  refine (Finset.sum_le_sum fun α _ => hα α).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have hprod := wickCompleteLabels_sum_product a (A p)
  refine hprod.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (E i).sum_comp (fun l =>
    if jetKernelOneStepWordColorMask (W.color i) l then B p i (W.degree i) l else 0)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
