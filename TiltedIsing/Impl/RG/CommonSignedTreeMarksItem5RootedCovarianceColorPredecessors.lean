-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAllocatedLabels

/-! # Original covariance color envelopes from the new-side predecessors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At a positive covariance birth shell, construct the child arrays and
bound every color of the original cutoff, with or without the required
ordinary tag. The only recursive inputs are the new-side predecessor
masses. The chosen arrays work for all colors at this allocation. -/
theorem covarianceColor_env_of_predecessorBounds
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M relativeChange activity L C : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (htX : D.item5ShellControl (j + 1) (X.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htY : D.item5ShellControl (j + 1) (Y.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htXY : X.RelativePairing Y (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
    (hζX : 1 + (X.history (j + 1)).2 ≠ 0) (hζY : 1 + (Y.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ relativeChange) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hUX : ‖1 + (X.history (j + 1)).2‖ ≤ 97 / 96) (hUY : ‖1 + (Y.history (j + 1)).2‖ ≤ 97 / 96)
    (hact : ‖1 + (Y.history (j + 1)).2‖ * relativeChange +
      ‖(Y.history (j + 1)).2 - (X.history (j + 1)).2‖ ≤ activity)
    (hL : 0 < L) (hLζ : L ≤ ‖1 + (Y.history (j + 1)).2‖)
    (hC : ∀ e v w, ‖Y.source (j + 1) e v w‖ ≤ C)
    (hsmall : max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ 1)
    (localActivity : Bool → ℝ)
    (hlocal : ∀ tag, (tag = true → some (j + 1) ∈ tags) →
      max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ localActivity tag)
    (ord : Bool → ENNReal) (hord : ∀ tag, ord tag < ⊤) (pred : Bool → Fin (r + 2) → ENNReal) :
    let t := j + 1
    let s := infraredScale D.shell t
    let old := X.toPrimitive.replaceBefore Y.toPrimitive t
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (t + 1)
    let ζ := 1 + (Y.history t).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let P := new.addressRemainder t
    let T := D.item5PositiveAddressTransport.remainder new t
    let l (i : Fin (r + 2)) := (item5AllocationSlots owner i).length
    let cap tag i := if l i = 0 then ord tag +
      (if keep tag [some t] then ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * localActivity tag) else 0)
      else pred tag i + ‖ζ‖ₑ * (if l i = 1 ∧ keep tag [] then
        (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
    (∀ tag, Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F (w tag)) κ b s s ≤ ord tag) →
    (∀ tag i o, l i = o + 1 → Env (item5RelativeOccurrenceRow P (T o) F (w tag) κ b s s) (pred tag i)) →
    ∃ B : Bool → (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∀ tag i, (∑' n, ∑ l, B tag i n l) ≤ cap tag i) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length),
        let mass tag i :=
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B tag i (d.degree i) l else 0
        let alloc := ((2 : ℝ) ^ word.length)⁻¹ *
          ((word.length.factorial : ℝ)⁻¹ *
            ∏ i, ((subword word (owner ∘ Fin.cast hw) i).length.factorial : ℝ))
        let coeff := if r + 1 ≤ d.pairs then
          ENNReal.ofReal activity * (ENNReal.ofReal alloc *
            ENNReal.ofReal (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d
              (1 / Real.sqrt (2 * L)) (Real.sqrt ((97 / 96 : ℝ) / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) else 0
        let row (tag : Bool) := CovarianceColorColumn.row (X := old) (Y := new) (j := t) (d := d)
          (pivot := pivot) (owner := owner) (c := c) F κ τ b (keep tag)
        Env (row false) (coeff * ∏ i, mass false i) ∧
        Env (row true) (coeff * ∑ p, ∏ i, mass (i == p) i) := by
  intro t s old new ζ keep w P T l cap hOrd hPos
  have hcurrent : new.history t = Y.history t ∧ new.source t = Y.source t := by
    have ht : t < t + 1 := Nat.lt_succ_self t
    constructor <;> simp only [new, Item5PrimitivePrefix.replaceBefore, ht, ite_true,
      Item5PrescribedExpansion.toPrimitive]
  have hζN : 1 + (new.history t).2 ≠ 0 := by rw [hcurrent.1]; exact hζY
  have hζle : ‖1 + (new.history t).2‖ ≤ 2 := by rw [hcurrent.1]; linarith
  have hCN e v w : ‖new.source t e v w‖ ≤ C := by rw [hcurrent.2]; exact hC e v w
  have hsmallN : max ‖(new.history t).1‖ ‖(new.history t).2‖ ≤ 1 := by rw [hcurrent.1]; exact hsmall
  have hlocalN tag (ht : keep tag [some t]) :
      max ‖(new.history t).1‖ ‖(new.history t).2‖ ≤ localActivity tag := by
    rw [hcurrent.1]
    exact hlocal tag fun h => by simpa only [List.mem_singleton, exists_eq_left] using ht h
  have hlabels tag i := covarianceChildLabelSlices_of_predecessor old new j owner i c F κ τ b M C
    (localActivity tag) hb hM hCN (keep tag) (ord tag) (pred tag i) (hord tag)
    hζN hζle hsmallN (hlocalN tag) (fun _ => hOrd tag) (fun o ho => hPos tag i o ho)
  let Hnew : Hist t := fun k => new.history k.val
  have hζ' : 1 + KernelChart.z Hnew = ζ := by
    change 1 + (new.history t).2 = ζ
    rw [hcurrent.1]
  choose B hB hchildren using hlabels
  refine ⟨B, ?_, ?_⟩
  · intro tag i
    have hh := hB tag i
    rw [hζ'] at hh
    change _ ≤ if (item5AllocationSlots owner i).length = 0 then
      ord tag + (if keep tag [some (j + 1)] then
        ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * localActivity tag) else 0)
      else pred tag i + ‖ζ‖ₑ * (if (item5AllocationSlots owner i).length = 1 ∧ keep tag [] then
        (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
    by_cases he : (item5AllocationSlots owner i).length = 0
    · rw [ite_eq_left he] at hh ⊢
      by_cases hk : keep tag [some (j + 1)] <;>
        (simp only [hk, ite_true, ite_false] at hh ⊢; exact hh)
    · rw [ite_eq_right he] at hh ⊢
      by_cases hk : (item5AllocationSlots owner i).length = 1 ∧ keep tag [] <;>
        (simp only [hk, ite_true, ite_false] at hh ⊢; exact hh)
  · intro d pivot mass alloc coeff row
    refine covarianceColor_env_of_labelSlices X Y t d pivot word hw owner c F tags
      hκ hτ (zero_lt_one.trans_le hb) htX htY htXY hζX hζY hd hc₁ hcΓ hM
      (by norm_num) hUX hUY hact hL hLζ B ?_
    intro tag i
    obtain ⟨U, V, hV, hpoint⟩ := hchildren tag i d pivot
    refine ⟨U, V, ?_, ?_⟩
    · change (∑' z, V z) ≤ ‖(1 + KernelChart.z Hnew)⁻¹ ^
        ((d.family.words i).length / 2)‖ₑ * mass tag i at hV
      rw [hζ'] at hV
      exact hV
    · intro π h z x mark α v e L
      obtain ⟨henv, hprice⟩ := hpoint π h z x mark
      let Lnew := (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component
        Hnew (new.source t) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
          (fun k => (α k, 0))).1
      have heq : Lnew = L := item5_centeredChild_orientation_congr _ _ _ _ i _
        (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
      change ENNReal.ofReal (Lnew.elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i) at hprice
      rw [heq] at hprice
      exact ⟨henv, hprice⟩

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
