-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedPredecessorLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFixedAllocation

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly

/-! # Fixed-allocation inherited bounds from the actual predecessor budgets -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The inherited predecessor activity of one component and one ordered
allocation. The only positive local term is the untouched singleton.
The incoming ratio in that term converts it to the old field units. -/
@[expose] noncomputable def inheritedChildLabelCap {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (c : Item5InputComponent)
    (l : ℕ) (pred : ENNReal) : ENNReal :=
  if l = 0 then
    if c ∈ Item5CenteredState.selection D (j + 1) [] then
      ∑' n, ∑ α, emptyChildLabelMass X Y j F κ τ b R keep k i c n α
    else 0
  else if c = .regular then
    pred + if i ≠ k ∧ l = 1 ∧ keep [] then ‖1 + (X.history (j + 1)).2‖ₑ *
      ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))
      else 0
  else 0

/-- Every arity and ordered allocation on the original cutoff has its
untagged and tagged bounds from the ordinary and positive predecessor
rows. The tag assignment is made before the complete color sum. -/
theorem inheritedFixedAllocation_env_of_predecessorRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hh : X.history (j + 1) = Y.history (j + 1)) (hΓ : X.source (j + 1) = Y.source (j + 1))
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M C : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hC : ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C)
    (pred : Bool → Fin (r + 2) → ENNReal) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let l i := (item5AllocationSlots owner i).length
    let B tag i := inheritedChildLabelCap X Y j F κ τ b (M * s) C (keep tag) k i (c i) (l i) (pred tag i)
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
    ζ ≠ 0 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ tag i, B tag i < ⊤) →
    (∀ tag i, l i = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k i) κ b s s < ⊤) →
    (∀ tag i, l i = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ (keep tag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ tag i o, l i = o + 1 → i = k →
      Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
        (D.item5PositiveAddressTransport.marked X Y (j + 1) o) F (w tag) κ b s s) (pred tag i)) →
    (∀ tag i o, l i = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) (decide (i < k)))
        (siblingRelativeTransport X Y (j + 1) (decide (i < k)) o) F (w tag) κ b s s) (pred tag i)) →
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j + 1)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep false))
      (cap * ∏ i, B false i) ∧
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j + 1)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep true))
      (cap * ∑ p, ∏ i, B (i == p) i) := by
  intro s ζ keep w l B cap hζ hreserve hfinite hreg hTaylor hmarked hsibling
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hchild tag i := inheritedChildLabelSlices_of_predecessor X Y j owner k i c hh hΓ F κ τ b
    (M * s) C hb (mul_nonneg hM hs.le) hC (keep tag) (pred tag i) hζ
    (hreg tag i) (hTaylor tag i) (fun o => hmarked tag i o) (fun o => hsibling tag i o)
  choose A hA hrows using hchild
  have hsum tag i : (∑' n, ∑ l, A tag i n l) ≤ B tag i := hA tag i
  obtain ⟨hall, htag⟩ := inheritedFixedAllocation_env_of_childLabelSlices X Y (j + 1)
    word hw pivot owner c k F tags hκ hτ hb hc₁ hcΓ hM hg A
    (fun tag i => (hsum tag i).trans_lt (hfinite tag i)) hζ hreserve
    (fun d tag i => hrows tag i d (pivot d))
  refine ⟨hall.of_le (fun _ _ => le_rfl) ?_, htag.of_le (fun _ _ => le_rfl) ?_⟩
  · exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hsum false i) cap
  · exact mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hsum (i == p) i) cap

/-- The sum over component tuples separates into the component sums
of the individual child activities, including at the tag location. -/
theorem inheritedChildLabelCap_tsum_componentProduct {n : ℕ}
    (B : Bool → Fin n → Item5InputComponent → ENNReal) (f : Fin n → Bool) :
    (∑' c : Fin n → Item5InputComponent, ∏ i, B (f i) i (c i)) =
      ∏ i, ∑ c ∈ Item5InputComponent.all, B (f i) i c := by
  rw [tsum_requestProduct]
  apply Finset.prod_congr rfl
  intro i _
  letI finiteComponent : Fintype Item5InputComponent :=
    ⟨Item5InputComponent.all, fun c => by cases c <;> simp [Item5InputComponent.all]⟩
  rw [tsum_fintype]
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
