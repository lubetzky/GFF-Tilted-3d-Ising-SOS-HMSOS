-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # The inherited branch on the original cutoff, as a numerical series -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The fixed-source-order inherited branching series. The arity
weight and the Taylor allocation factorial enter once. In the tagged
product only the tagged child replaces its activity. -/
@[expose] noncomputable def inheritedBranchSeries {m : ℕ} (word : SourceWord) (hw : word.length = m + 1)
    (lam : ℝ) (tag : Bool)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    ENNReal :=
  ∑' r : ℕ, ∑' owner, ∑' k,
    (ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))) *
    if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i

/-- The original inherited branch cutoff is bounded by the numerical
series of the actual predecessors. This covers arbitrary positive
arity and all ordered allocations, with both placements of the
interaction tag included in the same product rule. -/
theorem sourceWickBranch_env_of_inheritedPredecessorRows {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j + 1)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M C : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Bool → Fin (r + 2) → ENNReal) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
      (item5AllocationSlots owner i).length
    let B r owner k tag i := inheritedAllocatedChildBudget X Y j F κ τ b (M * s) C
      (keep tag) k i (l r owner i) (pred r owner k tag i)
    ζ ≠ 0 → ‖ζ‖ ≤ 2 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C) →
    (∀ r owner k tag i, 0 < l r owner i → pred r owner k tag i < ⊤) →
    (∀ (r : ℕ) (k i : Fin (r + 2)) tag, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k i) κ b s s < ⊤) →
    (∀ r owner k tag i o, l r owner i = o + 1 → i = k →
      Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
        (D.item5PositiveAddressTransport.marked X Y (j + 1) o) F (w tag) κ b s s)
        (pred r owner k tag i)) →
    (∀ r owner k tag i o, l r owner i = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
          (decide (i < k)))
        (siblingRelativeTransport X Y (j + 1) (decide (i < k)) o) F (w tag) κ b s s)
        (pred r owner k tag i)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y (j + 1) false)
      (D.item5PositiveAddressTransport.wick X Y (j + 1) false m) F (w tag) κ b s t)
      (inheritedBranchSeries word hw (c₁ / cΓ) tag B) := by
  intro X Y s t ζ keep w l B hζ hζnorm hreserve hg hC hpred hreg hmarked hsibling tag
  obtain ⟨hh, hΓ, _⟩ := P.inheritedCursors_current Q (j + 1) birth hbirth
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let R := M * s
  let W r (owner : Fin (m + 1) → Fin (r + 2)) :=
    ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
  let A r owner (c : Fin (r + 2) → Item5InputComponent) k tag i :=
    inheritedChildLabelCap X Y j F κ τ b R C (keep tag) k i (c i) (l r owner i) (pred r owner k tag i)
  let product (r : ℕ) (tag : Bool) (a : Bool → Fin (r + 2) → ENNReal) :=
    if tag then ∑ p, ∏ i, a (i == p) i else ∏ i, a false i
  let cap r owner c k := W r owner * product r tag (A r owner c k)
  have hnorm (r : ℕ) (k i : Fin (r + 2)) :
      ‖1 + ((if i < k then Y else X).history (j + 1)).2‖ ≤ 2 := by
    split_ifs <;> first | rw [← hh]; exact hζnorm | exact hζnorm
  have hT (r : ℕ) (k i : Fin (r + 2)) (tag : Bool) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y (j + 1) F τ (keep tag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [X.inheritedTaylorChild_mass Y (j + 1) F κ b τ (keep tag) k i]
    refine ENNReal.add_lt_top.mpr ⟨hreg r k i tag, ?_⟩
    split
    · let H : Hist (j + 1) := fun t => (if i < k then Y else X).history t.val
      have hζH : ‖1 + KernelChart.z H‖ ≤ 2 := hnorm r k i
      exact (D.item5TaylorOldLocal_joined_le hD H κ b hζH).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hB r owner k tag i : B r owner k tag i < ⊤ := by
    unfold B inheritedAllocatedChildBudget
    split
    · exact inheritedEmptyChildBudget_lt_top_of_regularMass X Y j F κ τ b R (max 1 M) hb
        (mul_nonneg hM hs.le) (le_max_left ..)
        (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le) (keep tag) k i (hnorm r k i)
        (hreg r k i tag)
    · rename_i hn
      refine ENNReal.add_lt_top.mpr ⟨hpred r owner k tag i (Nat.pos_of_ne_zero hn), ?_⟩
      split
      · exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
          (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
      · exact ENNReal.zero_lt_top
  have hCsum r owner k tag i :
      (∑ c ∈ Item5InputComponent.all, inheritedChildLabelCap X Y j F κ τ b R C (keep tag) k i c
        (l r owner i) (pred r owner k tag i)) = B r owner k tag i :=
    inheritedChildLabelCap_sum_components X Y j F κ τ b R C hb (keep tag) k i (l r owner i)
      (pred r owner k tag i) (fun _ => hreg r k i tag) (fun _ => hT r k i tag)
  have hcaps : ∀ r owner c k,
      Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j + 1)
        (pivot := pivot r) (owner := owner) (c := c) (k := k) F κ τ b (keep tag))
        (cap r owner c k) := by
    intro r owner c k
    have he := inheritedFixedAllocation_env_of_predecessorRows X Y j hh hΓ word hw (pivot r)
      owner c k F tags hκ hτ hb hc₁ hcΓ hM hg hC (pred r owner k) hζ hreserve
      (fun btag i => (inheritedChildLabelCap_le_allocatedBudget X Y j F κ τ b R C hb (keep btag)
        k i (l r owner i) (pred r owner k btag i) (c i) (fun _ => hreg r k i btag)
        (fun _ => hT r k i btag)).trans_lt (hB r owner k btag i))
      (fun btag i _ => hreg r k i btag) (fun btag i _ => hT r k i btag)
      (hmarked r owner k) (hsibling r owner k)
    cases tag
    · exact he.1
    · exact he.2
  refine (sourceWickBranch_env_of_groupedInherited P Q (j + 1) m birth hbirth pivot F κ τ b
    (keep tag) cap hcaps).of_le (fun _ _ => le_rfl) ?_
  apply le_of_eq
  unfold inheritedBranchSeries
  apply tsum_congr
  intro r
  apply tsum_congr
  intro owner
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  have hprod (f : Fin (r + 2) → Bool) :
      (∑' c : Fin (r + 2) → Item5InputComponent, ∏ i, A r owner c k (f i) i) =
        ∏ i, B r owner k (f i) i := by
    let A' (tag : Bool) (i : Fin (r + 2)) (c : Item5InputComponent) :=
      inheritedChildLabelCap X Y j F κ τ b R C (keep tag) k i c (l r owner i) (pred r owner k tag i)
    exact (inheritedChildLabelCap_tsum_componentProduct A' f).trans
      (Finset.prod_congr rfl fun i _ => hCsum r owner k (f i) i)
  change (∑' c, W r owner * product r tag (A r owner c k)) =
    W r owner * product r tag (B r owner k)
  rw [ENNReal.tsum_mul_left]
  congr 1
  cases tag
  · exact hprod (fun _ => false)
  · change (∑' c, ∑ p, ∏ i, A r owner c k (i == p) i) = ∑ p, ∏ i, B r owner k (i == p) i
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun p _ => hprod (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
