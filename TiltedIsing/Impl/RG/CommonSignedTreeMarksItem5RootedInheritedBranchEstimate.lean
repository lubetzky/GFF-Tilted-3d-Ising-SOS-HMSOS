-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # The inherited branch estimate from its recursive predecessors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Apply the activity count to the actual ordered child allocations.
The ordinary cap is charged on an untouched empty child and a tagged
sibling carries the tag activity. The singleton coefficient only enters
the lower-order part. -/
theorem sourceWickBranch_env_of_predecessorBounds {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j + 1)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (c.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Cs G δ δOrd q E ET : ℝ} {K qOrd d : ENNReal}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδOrd : 0 ≤ δOrd) (hδ₁ : δOrd ≤ 1) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : (c₁ / cΓ) * δOrd ≤ 1)
    (hK : 1 ≤ K) (hfinK : K < ⊤) (hqOrd : qOrd < ⊤) (hd : d < ⊤)
    (ordinaryMark : Bool → ENNReal) (side changed : Bool → ℕ → ENNReal)
    (hOrdMark : ∀ tag, ordinaryMark tag ≤ K)
    (hSide : ∀ tag u, u ≤ m → side tag u +
      (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b Cs)) ≤ K)
    (hChanged : ∀ tag u, u < m → changed tag u ≤ K)
    (hFull : changed false m = ENNReal.ofReal E ∧ changed true m = ENNReal.ofReal ET) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let activity (tag : Bool) := if tag then qOrd else 1
    let g := ENNReal.ofReal G
    let C := D.item5OrdinaryBranchLocalConstant b M
    let S := ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    ζ ≠ 0 → ‖ζ‖ ≤ 2 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ Cs * G) →
    max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ 1 →
    (∀ tag, keep tag [some (j + 1)] →
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ if tag then q else δ) →
    (∀ (r : ℕ) (k : Fin (r + 2)) tag,
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k k) κ b s s ≤
        d * activity tag * ordinaryMark tag) →
    (∀ (r : ℕ) (k i : Fin (r + 2)), i ≠ k → ∀ tag,
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) k i) κ b s s +
        ENNReal.ofReal (C * (if tag then q else δ)) ≤
          if tag then qOrd else ENNReal.ofReal δOrd) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
        (D.item5PositiveAddressTransport.marked X Y (j + 1) u) F (w tag) κ b s s)
      (d * activity tag * g ^ (u + 1) * changed tag u)) →
    (∀ u ≤ m, ∀ tag (z : Bool), Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) z)
        (siblingRelativeTransport X Y (j + 1) z u) F (w tag) κ b s s)
      (activity tag * g ^ (u + 1) * side tag u)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y (j + 1) false)
      (D.item5PositiveAddressTransport.wick X Y (j + 1) false m) F (w tag) κ b s t)
      (activity tag * (d * g ^ (m + 1)) *
        ((if tag then ENNReal.ofReal (2 * (c₁ / cΓ) * (δOrd * ET + E))
          else ENNReal.ofReal (2 * (c₁ / cΓ) * δOrd * E)) + K ^ (m + 3) * S)) := by
  intro X Y s t ζ keep w activity g C S hζ hζnorm hreserve hshell hCshell hhistory hlocal hreg hregSide hmarked hsibling tag
  obtain ⟨hh, _, _⟩ := P.inheritedCursors_current Q (j + 1) birth hbirth
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
    (item5AllocationSlots owner i).length
  let pred (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
      (a : Bool) (i : Fin (r + 2)) :=
    if i = k then d * activity a * g ^ (l r owner i) * changed a (l r owner i - 1)
    else activity a * g ^ (l r owner i) * side a (l r owner i - 1)
  let B r owner k a i := inheritedAllocatedChildBudget X Y j F κ τ b (M * s) (Cs * G)
    (keep a) k i (l r owner i) (pred r owner k a i)
  have hlength r owner i : l r owner i ≤ m + 1 := by
    exact (Finset.single_le_sum (f := l r owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (allocationLength_sum (m + 1) (r + 2) owner)
  have hactFin a : activity a < ⊤ := by cases a <;> simp [activity, hqOrd]
  have hsideFin a u (hu : u ≤ m) : side a u < ⊤ :=
    ((le_self_add).trans (hSide a u hu)).trans_lt hfinK
  have hchangedFin a u (hu : u ≤ m) : changed a u < ⊤ := by
    rcases lt_or_eq_of_le hu with h | rfl
    · exact (hChanged a u h).trans_lt hfinK
    · cases a
      · rw [hFull.1]; exact ENNReal.ofReal_lt_top
      · rw [hFull.2]; exact ENNReal.ofReal_lt_top
  have hpFin r owner k a i : pred r owner k a i < ⊤ := by
    have hu : l r owner i - 1 ≤ m := by have := hlength r owner i; omega
    have hgFin : g ^ l r owner i < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    unfold pred
    split
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hd (hactFin a)) hgFin)
        (hchangedFin a _ hu)
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (hactFin a) hgFin) (hsideFin a _ hu)
  have hrFin r (k i : Fin (r + 2)) a :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) k i) κ b s s < ⊤ := by
    by_cases hi : i = k
    · subst i
      exact (hreg r k a).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hd (hactFin a)) ((hOrdMark a).trans_lt hfinK))
    · refine (le_self_add.trans (hregSide r k i hi a)).trans_lt ?_
      cases a <;> simp [hqOrd]
  have hEmpty r owner (k i : Fin (r + 2)) a (hl : l r owner i = 0) :
      B r owner k a i ≤ if i = k then d * activity a * ordinaryMark a
        else if a then qOrd else ENNReal.ofReal δOrd := by
    unfold B inheritedAllocatedChildBudget
    rw [ite_eq_left hl]
    refine (inheritedEmptyChildBudget_le_of_history X Y j F κ τ b M hb hM hh (keep a) k i
      (if a then q else δ) hζnorm hhistory (fun h => hlocal a h.2) _ (le_refl _)).trans ?_
    by_cases hi : i = k
    · subst i
      simpa only [ne_eq, eq_self, not_true_eq_false, false_and, ite_false, ite_true, add_zero] using hreg r k a
    · rw [ite_eq_right hi]
      refine le_trans ?_ (hregSide r k i hi a)
      apply add_le_add le_rfl
      split
      · exact le_rfl
      · exact zero_le
  have hPos r owner (k i : Fin (r + 2)) a (hl : 0 < l r owner i) :
      B r owner k a i ≤ pred r owner k a i +
        if i ≠ k ∧ a = false ∧ l r owner i = 1 then
          ENNReal.ofReal (inheritedSingletonConstant b Cs) * g else 0 :=
    inheritedAllocatedChildBudget_le_of_positive X Y j F κ τ b (M * s) Cs G tags k i a _
      hl hCs hζnorm
  have hF r owner k i (hf : l r owner k = m + 1) :
      B r owner k false i ≤ (if i = k then d * g ^ (m + 1) * ENNReal.ofReal E else ENNReal.ofReal δOrd) ∧
      B r owner k true i ≤ qOrd * (if i = k then d * g ^ (m + 1) * ENNReal.ofReal ET else 1) := by
    by_cases hi : i = k
    · subst i
      have hl : 0 < l r owner k := by omega
      constructor
      · simpa [pred, hf, activity, hFull.1] using hPos r owner k k false hl
      · have h := hPos r owner k k true hl
        simp [pred, hf, activity, hFull.2] at h
        rw [ite_eq_left rfl]
        exact h.trans_eq (by ac_rfl)
    · have hl := allocationLength_eq_zero_of_full owner hf hi
      exact ⟨by simpa [hi] using hEmpty r owner k i false hl,
        by simpa [hi] using hEmpty r owner k i true hl⟩
  have hL r owner k p i (hl : l r owner k < m + 1) :
      B r owner k (if tag then i == p else false) i ≤
        (if i = k then d else 1) * (if tag = true ∧ i = p then qOrd else 1) *
          g ^ (l r owner i) *
          (if i ≠ k ∧ i ≠ p ∧ l r owner i = 0 then ENNReal.ofReal δOrd else K) := by
    let a := if tag then i == p else false
    have ha : activity a = if tag = true ∧ i = p then qOrd else 1 := by
      cases tag <;> simp [a, activity, beq_iff_eq]
    rw [← ha]
    change B r owner k a i ≤ _
    by_cases h0 : l r owner i = 0
    · apply (hEmpty r owner k i a h0).trans
      by_cases hi : i = k
      · have hk0 := hi ▸ h0
        simpa [hi, h0, hk0] using mul_le_mul_right (hOrdMark a) (d * activity a)
      · by_cases hp : i = p
        · subst i
          cases tag
          · simpa [hi, h0, a, activity] using
              (ENNReal.ofReal_le_one.mpr hδ₁).trans hK
          · simpa [hi, h0, a, activity] using mul_le_mul_right hK qOrd
        · simp [hi, hp, h0, a, activity, beq_iff_eq]
    · have hp : 0 < l r owner i := Nat.pos_of_ne_zero h0
      apply (hPos r owner k i a hp).trans
      simp only [h0, and_false, ite_false]
      by_cases hi : i = k
      · subst i
        have hm : l r owner k - 1 < m := by omega
        simpa [pred, h0] using mul_le_mul_right (hChanged a _ hm) (d * activity a * g ^ l r owner k)
      · have hm : l r owner i - 1 ≤ m := by have := hlength r owner i; omega
        have hlocal' : (if i ≠ k ∧ a = false ∧ l r owner i = 1 then
              ENNReal.ofReal (inheritedSingletonConstant b Cs) * g else 0) ≤
            activity a * g ^ l r owner i *
              (if a then 0 else ENNReal.ofReal (inheritedSingletonConstant b Cs)) := by
          split
          · rename_i h
            simp [h.2.1, h.2.2, activity, mul_comm]
          · exact zero_le
        simp only [pred, hi, ite_false, one_mul]
        refine (add_le_add le_rfl hlocal').trans ?_
        rw [← mul_add]
        exact mul_le_mul_right (hSide a _ hm) _
  refine (sourceWickBranch_env_of_inheritedPredecessorRows P Q j birth hbirth word hw pivot F tags
    hκ hτ (zero_lt_one.trans_le hb) hc₁ hcΓ hM pred hζ hζnorm hreserve hshell hCshell
      (fun r owner k a i _ => hpFin r owner k a i) hrFin ?_ ?_ tag).of_le (fun _ _ => le_rfl) ?_
  · intro r owner k a i u hu hi
    subst i
    change l r owner k = u + 1 at hu
    have hl := hlength r owner k
    rw [hu] at hl
    have hu' : u ≤ m := Nat.le_of_succ_le_succ hl
    simpa only [pred, hu, ite_true, Nat.add_sub_cancel] using hmarked u hu' a
  · intro r owner k a i u hu hi
    change l r owner i = u + 1 at hu
    have hl := hlength r owner i
    rw [hu] at hl
    have hu' : u ≤ m := Nat.le_of_succ_le_succ hl
    simpa only [pred, hi, hu, ite_false, Nat.add_sub_cancel] using hsibling u hu' a (decide (i < k))
  · exact inheritedBranchSeries_le_of_activityArrays word hw _ δOrd E ET tag
      (div_nonneg hc₁ hcΓ.le) hδOrd hδ₁ hE hET hsmall K g qOrd d hK B hF hL

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
