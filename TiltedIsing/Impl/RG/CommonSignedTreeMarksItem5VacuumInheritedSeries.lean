-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedGrouping
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # The inherited vacuum sum on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- An inherited chronological switch at a positive shell has the
stated numerical allocation series on its original vacuum cutoff.
The comparison covers every arity, including one child, and every
position of the ordinary tag. The budgets are those of the previous
shell, in the same field units and with the same segment filter. -/
theorem weightedVacuumRows_inherited_le_of_predecessors {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (birth : Option ℕ)
    (hbirth : ∀ a, birth = some a → a < j + 1)
    (e : SourceWord) (he : e.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M C : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : ∀ r, (Fin (m + 1) → Fin (r + 1)) → Fin (r + 1) → Bool → Fin (r + 1) → ENNReal) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let J := j + 1
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let ζ := 1 + (X.history J).2
    let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (item5AllocationSlots owner i).length
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    let B r owner k flag i := inheritedAllocatedChildBudget X Y j F κ τ b (M * s) C
      (keep flag) k i (l r owner i) (pred r owner k flag i)
    ζ ≠ 0 →
    ‖ζ‖ ≤ 2 →
    4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 / 2 →
    D.item5ShellControl J (X.paired J) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source J e v w‖ ≤ C) →
    (∀ r owner k flag i, 0 < l r owner i → pred r owner k flag i < ⊤) →
    (∀ (r : ℕ) (k i : Fin (r + 1)) flag, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep flag) k i) κ b s s < ⊤) →
    (∀ r owner k flag i o, l r owner i = o + 1 → i = k →
      Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y J)
        (D.item5PositiveAddressTransport.marked X Y J o) F (w flag) κ b s s) (pred r owner k flag i)) →
    (∀ r owner k flag i o, l r owner i = o + 1 → i ≠ k →
      Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder J) (Y.addressRemainder J) (decide (i < k)))
        (siblingRelativeTransport X Y J (decide (i < k)) o) F (w flag) κ b s s) (pred r owner k flag i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' p : Item5PinnedSources m u, ∑' v,
        Item5Observation.weightedVacuumRow X Y J F κ τ tag tags (item5VacuumPinnedWord p) v) ≤
      ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
          ∏ i, ((l r owner i).factorial : ℝ)) *
        ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i) := by
  intro X Y J s t ζ l keep w B hζ hζnorm hreserve hg hC hpred hreg hmarked hsibling
  obtain ⟨hh, hΓ, hpair⟩ := P.inheritedCursors_current Q J birth hbirth
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let R := M * s
  let W r (owner : Fin (m + 1) → Fin (r + 1)) :=
    ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
      ∏ i, ((l r owner i).factorial : ℝ)) * ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)
  let A r owner (c : Fin (r + 1) → Item5InputComponent) k flag i :=
    inheritedChildLabelCap X Y j F κ τ b R C (keep flag) k i (c i) (l r owner i) (pred r owner k flag i)
  let product (r : ℕ) (a : Bool → Fin (r + 1) → ENNReal) :=
    if tag then ∑ p, ∏ i, a (i == p) i else ∏ i, a false i
  have hnorm (r : ℕ) (k i : Fin (r + 1)) :
      ‖1 + ((if i < k then Y else X).history J).2‖ ≤ 2 := by
    split_ifs <;> first | rw [← hh]; exact hζnorm | exact hζnorm
  have hT (r : ℕ) (k i : Fin (r + 1)) (flag : Bool) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild Y J F τ (keep flag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [X.inheritedTaylorChild_mass Y J F κ b τ (keep flag) k i]
    refine ENNReal.add_lt_top.mpr ⟨hreg r k i flag, ?_⟩
    split
    · let H : Hist J := fun t => (if i < k then Y else X).history t.val
      have hζH : ‖1 + KernelChart.z H‖ ≤ 2 := hnorm r k i
      exact (D.item5TaylorOldLocal_joined_le hD H κ b hζH).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hB r owner k flag i : B r owner k flag i < ⊤ := by
    unfold B inheritedAllocatedChildBudget
    split
    · exact inheritedEmptyChildBudget_lt_top_of_regularMass X Y j F κ τ b R (max 1 M) hb
        (mul_nonneg hM hs.le) (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)
        (keep flag) k i (hnorm r k i) (hreg r k i flag)
    · rename_i hn
      refine ENNReal.add_lt_top.mpr ⟨hpred r owner k flag i (Nat.pos_of_ne_zero hn), ?_⟩
      split
      · exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
          (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top))
      · exact ENNReal.zero_lt_top
  have hCsum r owner k flag i :
      (∑ c ∈ Item5InputComponent.all, inheritedChildLabelCap X Y j F κ τ b R C (keep flag) k i c
        (l r owner i) (pred r owner k flag i)) = B r owner k flag i :=
    inheritedChildLabelCap_sum_components X Y j F κ τ b R C hb (keep flag) k i (l r owner i)
      (pred r owner k flag i) (fun _ => hreg r k i flag) (fun _ => hT r k i flag)
  let S r (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1)) c
      (d : SourceRGVacuumColorDatum (r + 1)) :=
    ∑ h : ChannelIx d.family,
      ∑' z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i,
      ∑' x : {x : Fin (r + 1) → Pt // x (owner 0) = 0},
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let out := (item5VacuumRootedLabelEquiv d u).symm v
        Item5Observation.weightedVacuumRow X Y J F κ τ tag tags (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  have hS r owner k c : scale * (∑' d, S r owner k c d) ≤ W r owner * product r (A r owner c k) :=
    sum_inheritedAllocation_le_of_predecessors X Y j hh.symm hΓ.symm e he owner c k F tags tag u
      hκ hτ hb hc₁ hcΓ hM hg hC (pred r owner k) hζ hreserve
      (fun flag i => (inheritedChildLabelCap_le_allocatedBudget X Y j F κ τ b R C hb (keep flag) k i
        (l r owner i) (pred r owner k flag i) (c i) (fun _ => hreg r k i flag)
        (fun _ => hT r k i flag)).trans_lt (hB r owner k flag i))
      (fun flag i _ => hreg r k i flag) (fun flag i _ => hT r k i flag)
      (hmarked r owner k) (hsibling r owner k)
  rw [tsum_weightedVacuumRow_eq_inherited_of_current X Y J m hh hΓ hpair F κ τ tag tags u]
  change scale * (∑' r, ∑' d, ∑ owner, ∑ k, ∑' c, S r owner k c d) ≤ _
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
  refine Finset.sum_le_sum fun owner _ => Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun c => hS r owner k c).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hprod (f : Fin (r + 1) → Bool) :
      (∑' c : Fin (r + 1) → Item5InputComponent, ∏ i, A r owner c k (f i) i) =
        ∏ i, B r owner k (f i) i := by
    let A' (flag : Bool) (i : Fin (r + 1)) (c : Item5InputComponent) :=
      inheritedChildLabelCap X Y j F κ τ b R C (keep flag) k i c (l r owner i) (pred r owner k flag i)
    exact (inheritedChildLabelCap_tsum_componentProduct A' f).trans
      (Finset.prod_congr rfl fun i _ => hCsum r owner k (f i) i)
  cases tag
  · exact hprod (fun _ => false)
  · change (∑' c, ∑ p, ∏ i, A r owner c k (i == p) i) = ∑ p, ∏ i, B r owner k (i == p) i
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun p _ => hprod (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
