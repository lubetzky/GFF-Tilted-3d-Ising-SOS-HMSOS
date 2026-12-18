-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchComponentBudget

import Mathlib.Tactic

/-! # Untouched branches with a strict lower-order forcing bound -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (inheritedSingletonConstant inheritedEmptyChildBudget
  inheritedEmptyChildBudget_le_of_history allocationLength_sum allocationLength_eq_zero_of_full
  untouchedBranchSeries untouchedBranchSeries_le_of_activityArrays)

/-- Sum every untouched branch on the original cutoff. The positively
allocated child keeps its own source-pinned envelope, and an empty
child pays its ordinary local activity on the original shell tag.
The forcing bound uses only strict lower orders. At order one the
full-order cap includes the running singleton. -/
theorem untouchedWickBranch_env_of_predecessorBounds_strict {D : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (c.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Cs G δ δOrd q E ET : ℝ} {K qOrd : ENNReal}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδOrd : 0 ≤ δOrd) (hδ₁ : δOrd ≤ 1) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : (c₁ / cΓ) * δOrd ≤ 1)
    (hK : 1 ≤ K) (hfinK : K < ⊤) (hqOrd : qOrd < ⊤)
    (side : Bool → ℕ → ENNReal)
    (hSide : ∀ tag u, u < m → side tag u +
      (if tag = false ∧ u = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ K)
    (hFull : side false m +
      (if m = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ ENNReal.ofReal E ∧
      side true m ≤ ENNReal.ofReal ET) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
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
    (∀ (r : ℕ) (k i : Fin (r + 2)), i ≠ k → ∀ tag,
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep tag) k i) κ b s s +
        ENNReal.ofReal (C * (if tag then q else δ)) ≤
          if tag then qOrd else ENNReal.ofReal δOrd) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
        (D.item5PositiveAddressTransport.remainder X (j + 1) u) F (w tag) κ b s s)
      (activity tag * g ^ (u + 1) * side tag u)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses (j + 1) false)
      (X.unchangedWickTransport (j + 1) m) F (w tag) κ b s t)
      (activity tag * g ^ (m + 1) *
        ((if tag then ENNReal.ofReal (2 * (c₁ / cΓ) * (δOrd * ET + E))
          else ENNReal.ofReal (2 * (c₁ / cΓ) * δOrd * E)) + K ^ (m + 3) * S)) := by
  intro s t ζ keep w activity g C S hζ hζnorm hreserve hshell hCshell hhistory hlocal hregSide hpred tag
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
    (item5AllocationSlots owner i).length
  let pred (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (a : Bool) (i : Fin (r + 2)) :=
    activity a * g ^ (l r owner i) * side a (l r owner i - 1)
  let A r owner a i c := untouchedChildLabelCap X j F κ τ b (M * s) (Cs * G)
    (keep a) (owner 0) i c (l r owner i) (pred r owner a i)
  let B r owner a i := ∑ c ∈ Item5InputComponent.all, A r owner a i c
  have hlength r owner i : l r owner i ≤ m + 1 := by
    exact (Finset.single_le_sum (f := l r owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (allocationLength_sum (m + 1) (r + 2) owner)
  have hne r owner i (hl : l r owner i = 0) : i ≠ owner 0 := by
    intro hi
    have hm := item5AllocationSlots_mem owner i ⟨0, hi.symm⟩
    rw [List.length_eq_zero_iff.mp hl] at hm
    exact List.not_mem_nil hm
  have hrFin r owner i a (hl : l r owner i = 0) :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep a) (owner 0) i)
        κ b s s < ⊤ := by
    refine (le_self_add.trans (hregSide r _ i (hne r owner i hl) a)).trans_lt ?_
    cases a <;> simp [hqOrd]
  have htFin r owner i a (hl : l r owner i = 0) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X (j + 1) F τ (keep a)
        (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [X.inheritedTaylorChild_mass X (j + 1) F κ b τ (keep a) (owner 0) i]
    split
    · let H : Hist (j + 1) := fun t => X.history t.val
      have hH : (fun t : Fin (j + 2) => (if i < owner 0 then X else X).history t.val) = H := by
        funext t
        rw [ite_self]
      rw [hH]
      exact ENNReal.add_lt_top.mpr ⟨hrFin r owner i a hl,
        (D.item5TaylorOldLocal_joined_le hD H κ b hζnorm).trans_lt ENNReal.ofReal_lt_top⟩
    · rw [add_zero]
      exact hrFin r owner i a hl
  have hB r owner a i : B r owner a i =
      if l r owner i = 0 then inheritedEmptyChildBudget X X j F κ τ b (M * s) (keep a) (owner 0) i
      else A r owner a i .regular :=
    untouchedChildLabelCap_sum_components X j F κ τ b (M * s) (Cs * G) (zero_lt_one.trans_le hb)
      (keep a) (owner 0) i _ _ (hrFin r owner i a) (htFin r owner i a)
  have hEmpty r owner a i (hl : l r owner i = 0) :
      B r owner a i ≤ if a then qOrd else ENNReal.ofReal δOrd := by
    rw [hB, ite_eq_left hl]
    refine (inheritedEmptyChildBudget_le_of_history X X j F κ τ b M hb hM rfl
      (keep a) (owner 0) i (if a then q else δ) hζnorm hhistory (fun h => hlocal a h.2)
      _ (le_refl _)).trans ?_
    refine le_trans ?_ (hregSide r _ i (hne r owner i hl) a)
    exact add_le_add le_rfl (by split <;> simp [C])
  have hPos r owner a i (hl : 0 < l r owner i) :
      B r owner a i ≤ activity a * g ^ (l r owner i) *
        (side a (l r owner i - 1) +
          if a = false ∧ l r owner i - 1 = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) := by
    rw [hB, ite_eq_right hl.ne', mul_add]
    have hk : keep a = (fun ts => a = true → ∃ v ∈ ts, v ∈ tags) := by
      funext ts
      cases a <;> simp [keep]
    rw [show A r owner a i .regular = untouchedChildLabelCap X j F κ τ b (M * s) (Cs * G)
      (keep a) (owner 0) i .regular (l r owner i) (pred r owner a i) from rfl, hk]
    refine (untouchedChildLabelCap_positive_le X j F κ τ b (M * s) Cs G tags
      (owner 0) i a (pred r owner a i) hl hCs hζnorm).trans (add_le_add le_rfl ?_)
    split
    · rename_i ht
      simp [ht.1, ht.2, activity, g, mul_comm]
    · exact zero_le
  have hSideFinite a u (hu : u ≤ m) :
      side a u + (if a = false ∧ u = 0 then
        ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) < ⊤ := by
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact (hSide a u hlt).trans_lt hfinK
    · cases a
      · exact (by simpa only [Bool.false_eq_true, and_true, true_and] using
          hFull.1.trans_lt ENNReal.ofReal_lt_top)
      · simpa using hFull.2.trans_lt ENNReal.ofReal_lt_top
  have hfin r owner a i : B r owner a i < ⊤ := by
    by_cases h0 : l r owner i = 0
    · refine (hEmpty r owner a i h0).trans_lt ?_
      cases a <;> simp [hqOrd]
    · have hact : activity a < ⊤ := by cases a <;> simp [activity, hqOrd]
      have hl := hlength r owner i
      exact (hPos r owner a i (Nat.pos_of_ne_zero h0)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
          (hSideFinite a _ (by omega)))
  have hF r owner i (hf : l r owner (owner 0) = m + 1) :
      B r owner false i ≤ (if i = owner 0 then g ^ (m + 1) * ENNReal.ofReal E else ENNReal.ofReal δOrd) ∧
      B r owner true i ≤ qOrd * (if i = owner 0 then g ^ (m + 1) * ENNReal.ofReal ET else 1) := by
    by_cases hi : i = owner 0
    · subst i
      have hl : 0 < l r owner (owner 0) := by omega
      constructor
      · refine (hPos r owner false (owner 0) hl).trans ?_
        simpa [hf, activity] using mul_le_mul_right hFull.1 (g ^ (m + 1))
      · refine (hPos r owner true (owner 0) hl).trans ?_
        simp only [hf, Nat.add_sub_cancel, activity, ite_true, ite_false, Bool.true_eq_false,
          false_and, add_zero, eq_self]
        simpa only [mul_assoc] using mul_le_mul_right (mul_le_mul_right hFull.2 (g ^ (m + 1))) qOrd
    · have hl := allocationLength_eq_zero_of_full owner hf hi
      exact ⟨by simpa [hi] using hEmpty r owner false i hl, by simpa [hi] using hEmpty r owner true i hl⟩
  have hL r owner p i (hl : l r owner (owner 0) < m + 1) :
      B r owner (if tag then i == p else false) i ≤
          (if tag = true ∧ i = p then qOrd else 1) * g ^ (l r owner i) *
          (if i ≠ owner 0 ∧ i ≠ p ∧ l r owner i = 0 then ENNReal.ofReal δOrd else K) := by
    let a := if tag then i == p else false
    have ha : activity a = if tag = true ∧ i = p then qOrd else 1 := by
      cases tag <;> simp [a, activity, beq_iff_eq]
    rw [← ha]
    change B r owner a i ≤ _
    by_cases h0 : l r owner i = 0
    · apply (hEmpty r owner a i h0).trans
      have hi := hne r owner i h0
      by_cases hp : i = p
      · subst i
        cases tag
        · simpa [hi, h0, a, activity] using (ENNReal.ofReal_le_one.mpr hδ₁).trans hK
        · simpa [hi, h0, a, activity] using mul_le_mul_right hK qOrd
      · simp [hi, hp, h0, a, activity, beq_iff_eq]
    · have hlen : l r owner i < m + 1 := by
        refine lt_of_le_of_ne (hlength r owner i) (fun he => ?_)
        by_cases hi : owner 0 = i
        · exact (ne_of_lt hl) (hi ▸ he)
        · have hzero := allocationLength_eq_zero_of_full owner he hi
          have hroot := item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩
          rw [List.length_eq_zero_iff.mp hzero] at hroot
          exact List.not_mem_nil hroot
      refine (hPos r owner a i (Nat.pos_of_ne_zero h0)).trans ?_
      simpa only [h0, and_false, ite_false] using mul_le_mul_right (hSide a _ (by omega))
        (activity a * g ^ l r owner i)
  refine (Item5UntouchedRootedColumn.original_env_of_fixedAllocation_products X (j + 1) m
    pivot word hw (c₁ / cΓ) tag F (w tag) κ b s t A ?_).of_le (fun _ _ => le_rfl) ?_
  · intro r owner c
    have hfin' a i : A r owner a i (c i) < ⊤ := by
      have hc : c i ∈ Item5InputComponent.all := by cases c i <;> simp [Item5InputComponent.all]
      exact (Finset.single_le_sum (f := A r owner a i) (fun _ _ => zero_le) hc).trans_lt (hfin r owner a i)
    obtain ⟨h₀, h₁⟩ := untouchedFixedAllocation_env_of_predecessorRows X j word hw pivot owner c
      F tags hκ hτ (zero_lt_one.trans_le hb) hc₁ hcΓ hM hshell hCshell (pred r owner) hζ hreserve
      hfin' (fun a i => hrFin r owner i a) (fun a i => htFin r owner i a) (by
        intro a i u hu
        change l r owner i = u + 1 at hu
        have hl := hlength r owner i
        rw [hu] at hl
        have hu' : u ≤ m := Nat.le_of_succ_le_succ hl
        simpa only [pred, hu, Nat.add_sub_cancel] using hpred u hu' a)
    cases tag
    · exact h₀
    · exact h₁
  · exact untouchedBranchSeries_le_of_activityArrays word hw _ δOrd E ET tag
      (div_nonneg hc₁ hcΓ.le) hδOrd hδ₁ hE hET hsmall K g qOrd hK B hF hL

/-- Apply the untouched branch estimate using the ordinary predecessor
mass on the same cutoff. The current ordinary local activity is priced
from the primitive history and its own tag. The lower-order budget
is independent of both full-order caps. -/
theorem untouchedWickBranch_env_of_ordinaryCutoff_strict {D : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Cs G δ q B₀ E ET : ℝ} {K : ENNReal}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hB₀ : 0 ≤ B₀) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hK : 1 ≤ K) (hfinK : K < ⊤)
    (side : Bool → ℕ → ENNReal)
    (hSide : ∀ tag u, u < m → side tag u +
      (if tag = false ∧ u = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ K)
    (hFull : side false m +
      (if m = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ ENNReal.ofReal E ∧
      side true m ≤ ENNReal.ofReal ET) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let lam := c₁ / cΓ
    let g := ENNReal.ofReal G
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ Cs * G) →
    max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ 1 →
    (∀ tag, keep tag [some (j + 1)] →
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ if tag then q else δ) →
    (∀ tag, Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder (j + 1) r.slot).cutoffMass F (w tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if tag then q else δ))) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
      (D.item5PositiveAddressTransport.remainder X (j + 1) u) F (w tag) κ b s s)
      ((if tag then ENNReal.ofReal q else 1) * g ^ (u + 1) * side tag u)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses (j + 1) false)
      (X.unchangedWickTransport (j + 1) m) F (w tag) κ b s t)
      ((if tag then ENNReal.ofReal (U * q) else 1) * g ^ (m + 1) *
        ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
          else ENNReal.ofReal (2 * lam * (U * δ) * E)) + K ^ (m + 3) * S)) := by
  intro s t ζ keep w U lam g S hUδ hLamδ hζ hζnorm hreserve hshell hCshell
    hhistory hlocal hOrd hPred tag
  let C := D.item5OrdinaryBranchLocalConstant b M
  have hC : 0 ≤ C := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hSib (r : ℕ) (k i : Fin (r + 2)) (hi : i ≠ k) (a : Bool) :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep a) k i) κ b s s +
        ENNReal.ofReal (C * (if a then q else δ)) ≤
        if a then ENNReal.ofReal (U * q) else ENNReal.ofReal (U * δ) := by
    have hh : X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep a) k i =
        fun v => (X.addressRemainder (j + 1) v.slot).cutoffMass F (w a) := by
      funext v
      unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
      rw [ite_eq_right hi, ite_self]
    rw [hh]
    have ha : 0 ≤ (if a then q else δ) := by cases a <;> assumption
    refine (add_le_add (hOrd a) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hB₀ ha) (mul_nonneg hC ha), ← add_mul]
    cases a
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hq)
  refine untouchedWickBranch_env_of_predecessorBounds_strict X j word hw pivot F tags
    hκ hτ hb hc₁ hcΓ hM hCs (mul_nonneg hU₀ hδ) hUδ hE hET hLamδ
    hK hfinK ENNReal.ofReal_lt_top side hSide hFull hζ hζnorm hreserve hshell
    hCshell hhistory hlocal hSib ?_ tag
  intro u hu a
  refine (hPred u hu a).of_le (fun _ _ => le_rfl) ?_
  have hq' : ENNReal.ofReal q ≤ ENNReal.ofReal (U * q) :=
    ENNReal.ofReal_le_ofReal (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hq)
  cases a
  · exact le_rfl
  · exact mul_le_mul_left (mul_le_mul_left hq' _) _

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
