-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFixedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPredecessorLabels

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGrouped

/-! # Untouched allocation envelopes from the actual predecessor rows -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (emptyChildLabelMass)

/-- The untouched child activity is the ordinary joined label sum at
empty allocation and the source-relative predecessor cap at positive
allocation. The running singleton has an empty interaction tag list. -/
@[expose] noncomputable def untouchedChildLabelCap {D : KernelChart} {r : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (c : Item5InputComponent)
    (l : ℕ) (pred : ENNReal) : ENNReal :=
  if l = 0 then
    if c ∈ Item5CenteredState.selection D (j + 1) [] then
      ∑' n, ∑ α, emptyChildLabelMass X X j F κ τ b R keep k i c n α
    else 0
  else if c = .regular then
    pred + if l = 1 ∧ keep [] then ‖1 + (X.history (j + 1)).2‖ₑ *
      ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))
      else 0
  else 0

/-- The fixed allocation carrier and the grouped rooted column read the
same occurrence on the original cutoff. -/
theorem fixedAllocationRow_eq_grouped {D : KernelChart} {r m : ℕ}
    {X : Item5PrimitivePrefix D} {j : ℕ}
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X j (pivot r) owner c) :
    fixedAllocationRow F w κ b u p =
      Item5UntouchedRootedColumn.row F w κ b (infraredScale D.shell j)
        (infraredScale D.shell (j + 1)) u
        (Item5UntouchedRootedColumn.groupedEquiv X j m pivot ⟨r, owner, c, p⟩) := by
  rcases p with ⟨d, π, h, z, x, a⟩
  rfl

/-- Each fixed allocation and component tuple on the original cutoff
has its tagged and untagged envelopes from the ordinary field-pinned
and source-relative predecessor bounds. -/
theorem untouchedFixedAllocation_env_of_predecessorRows
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M C : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hC : ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C)
    (pred : Bool → Fin (r + 2) → ENNReal) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let k := owner 0
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let l i := (item5AllocationSlots owner i).length
    let B tag i := untouchedChildLabelCap X j F κ τ b (M * s) C (keep tag) k i (c i) (l i) (pred tag i)
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
    ζ ≠ 0 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ tag i, B tag i < ⊤) →
    (∀ tag i, l i = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep tag) k i) κ b s s < ⊤) →
    (∀ tag i, l i = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X (j + 1) F τ (keep tag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ tag i o, l i = o + 1 →
      Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
        (D.item5PositiveAddressTransport.remainder X (j + 1) o) F (w tag) κ b s s) (pred tag i)) →
    let row tag (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X (j + 1) (pivot r) owner c) :=
      Item5UntouchedRootedColumn.row F (w tag) κ b s t u
        (Item5UntouchedRootedColumn.groupedEquiv X (j + 1) m pivot ⟨r, owner, c, p⟩)
    Env (row false) (cap * ∏ i, B false i) ∧
    Env (row true) (cap * ∑ p, ∏ i, B (i == p) i) := by
  intro s t ζ k keep w l B cap hζ hreserve hfinite hreg hTaylor hpred row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hchild tag i := untouchedChildLabelSlices_of_predecessor X j owner i c F κ τ b
    (M * s) C hb (mul_nonneg hM hs.le) hC (keep tag) (pred tag i) hζ
    (hreg tag i) (hTaylor tag i) (hpred tag i)
  choose A hA hrows using hchild
  have hsum tag i : (∑' n, ∑ l, A tag i n l) ≤ B tag i := hA tag i
  obtain ⟨hall, htag⟩ := untouchedFixedAllocation_env_of_childLabelSlices X (j + 1)
    word hw pivot owner c F tags hκ hτ hb hc₁ hcΓ hM hg A
    (fun tag i => (hsum tag i).trans_lt (hfinite tag i)) hζ hreserve
    (fun d tag i => hrows tag i d (pivot r d))
  have hrow (tag : Bool) (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X
      (j + 1) (pivot r) owner c) :
      row tag u p ≤ fixedAllocationRow F (w tag) κ b u p :=
    (fixedAllocationRow_eq_grouped pivot owner c F (w tag) κ b u p).symm.le
  refine ⟨hall.of_le (hrow false) ?_, htag.of_le (hrow true) ?_⟩
  · exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hsum false i) cap
  · exact mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hsum (i == p) i) cap

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
