-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialMarkedProfileAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedSeriesBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

/-! # Initial marked branches with a fixed source -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At the initial endpoint switch, all positive allocations are
bounded on the original cutoff from relative endpoint envelopes. If the
positive endpoint is common to the two sides, the branch must take its
change from an ordinary child. The second activity can come from any
distinct ordinary sibling. -/
theorem sourceWickBranch_initialEndpoint_env_of_relativeEnvelopes
    {D : KernelChart} (X Q : Item5PrimitivePrefix D) {m : ℕ}
    (word : SourceWord) (hw : word.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b c₁ cΓ M δ q aIn : ℝ} {G : ENNReal}
    (hG : G < ⊤) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hwide : κ + 12 * τ ≤ κWide)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : c₁ / cΓ * δ ≤ 1) (hz : (X.history 0).2 = 0)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let Y := X.replaceBefore Q 0
    let s := infraredScale D.shell 0
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → none ∈ tags →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q) →
    wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn →
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let T := D.item5PositiveAddressTransport
    (∀ o tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 0)
      (T.marked X Y 0 o) F (w tag) κ b s s) 0) →
    (∀ o tag z, Env (item5RelativeOccurrenceRow
      (Item5ChildRequest.siblingSide (X.addressRemainder 0) (Y.addressRemainder 0) z)
      (siblingRelativeTransport X Y 0 z o) F (w tag) κ b s s) (if tag then 0 else G ^ (o + 1))) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 false)
      (T.wick X Y 0 false m) F (w tag) κ b s (infraredScale D.shell 1))
      ((if tag then ENNReal.ofReal q else 1) * (ENNReal.ofReal aIn * G ^ (m + 1)) *
        item5SourceAllocationCount (c₁ / cΓ) m) := by
  intro Y s hOrd hTag hDiff keep w T hMark hSide tag
  let lam := c₁ / cΓ
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let B (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) k z i :=
    initialFixedSourceChildCap i k (item5AllocationSlots owner i).length z
      (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal aIn) G
  let W (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) :=
    ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * lam ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
  let cap r owner (c : Fin (r + 2) → Item5InputComponent) k :=
    if c = (fun _ => .regular) then W r owner *
      (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i) else 0
  have henv := sourceWickBranch_env_of_groupedInherited X Q 0 m none
    (fun _ h => by cases h) pivot F κ τ b (keep tag) cap (fun r owner c k =>
      initialEndpointFixedAllocation_env_of_relativeEnvelopes X Y rfl rfl hz
        word hw (pivot r) owner k c F tags hG hκ hτ hb hwide h₁ hΓ hM hreserve hg
        hOrd hTag hDiff hMark hSide tag)
  refine henv.of_le (fun _ _ => le_rfl) ?_
  have hsum : (∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k) =
      inheritedBranchSeries word hw lam tag B := by
    unfold inheritedBranchSeries
    apply tsum_congr
    intro r
    apply tsum_congr
    intro owner
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro k
    rw [tsum_eq_single (fun _ => .regular)]
    · exact ite_eq_left rfl
    · intro c hc
      exact ite_eq_right hc
  rw [hsum]
  have hfull r owner k i (h : (item5AllocationSlots owner k).length = m + 1) :
      B r owner k false i ≤ (if i = k then ENNReal.ofReal aIn * G ^ (m + 1) * ENNReal.ofReal 0
        else ENNReal.ofReal δ) ∧
      B r owner k true i ≤ ENNReal.ofReal q * (if i = k then ENNReal.ofReal aIn * G ^ (m + 1) *
        ENNReal.ofReal 0 else 1) := by
    by_cases hi : i = k
    · subst i
      simp only [B, initialFixedSourceChildCap, h, Nat.succ_ne_zero, eq_self, false_and,
        ite_true, ite_false, ENNReal.ofReal_zero, mul_zero, le_refl, and_self]
    · have hl := allocationLength_eq_zero_of_full owner h hi
      simp only [B, initialFixedSourceChildCap, hi, hl, eq_self, ite_true, ite_false, Bool.false_eq_true,
        mul_one, le_refl, and_self]
  have hlower r owner k p i (_ : (item5AllocationSlots owner k).length < m + 1) :
      B r owner k (if tag then i == p else false) i ≤
        (if i = k then ENNReal.ofReal aIn else 1) *
          (if tag = true ∧ i = p then ENNReal.ofReal q else 1) *
          G ^ (item5AllocationSlots owner i).length *
          (if i ≠ k ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0
            then ENNReal.ofReal δ else 1) := by
    have htag : ((if tag then i == p else false) = true) ↔ tag = true ∧ i = p := by
      cases tag <;> simp
    by_cases hi : i = k
    · subst i
      by_cases hl : (item5AllocationSlots owner k).length = 0
      · have hn := List.length_eq_zero_iff.mp hl
        by_cases hs : tag = true ∧ k = p
        · have ht : (if tag then k == p else false) = true := htag.mpr hs
          simp [B, initialFixedSourceChildCap, hn, ht, hs]
        · have ht : (if tag then k == p else false) = false := Bool.eq_false_iff.mpr
            (fun ht => hs (htag.mp ht))
          simp [B, initialFixedSourceChildCap, hn, ht, hs]
      · have hn : item5AllocationSlots owner k ≠ [] := fun h => hl (List.length_eq_zero_iff.mpr h)
        simp [B, initialFixedSourceChildCap, hn]
    · by_cases hl : (item5AllocationSlots owner i).length = 0
      · have hn := List.length_eq_zero_iff.mp hl
        by_cases hs : tag = true ∧ i = p
        · have ht : (if tag then i == p else false) = true := htag.mpr hs
          obtain ⟨hs₀, rfl⟩ := hs
          simp [B, initialFixedSourceChildCap, hi, hn, ht, hs₀]
        · have ht : (if tag then i == p else false) = false := Bool.eq_false_iff.mpr
            (fun ht => hs (htag.mp ht))
          by_cases hp : i = p
          · subst p
            cases tag <;> simp [B, initialFixedSourceChildCap, hi, hn, ht, hs, ENNReal.ofReal_le_one.mpr hδ₁]
          · simp [B, initialFixedSourceChildCap, hi, hn, ht, hs, hp]
      · have hn : item5AllocationSlots owner i ≠ [] := fun h => hl (List.length_eq_zero_iff.mpr h)
        by_cases hs : tag = true ∧ i = p
        · have ht : (if tag then i == p else false) = true := htag.mpr hs
          simp [B, initialFixedSourceChildCap, hi, hn, ht]
        · have ht : (if tag then i == p else false) = false := Bool.eq_false_iff.mpr
            (fun ht => hs (htag.mp ht))
          simp [B, initialFixedSourceChildCap, hi, hn, ht, hs]
  have h := inheritedBranchSeries_le_of_activityArrays word hw lam δ 0 0 tag
    (div_nonneg h₁ hΓ.le) hδ hδ₁ le_rfl le_rfl hsmall (1 : ENNReal) G
    (ENNReal.ofReal q) (ENNReal.ofReal aIn) le_rfl B hfull hlower
  simpa only [mul_zero, add_zero, ENNReal.ofReal_zero, ite_self, one_pow, one_mul, zero_add, hw, item5SourceAllocationCount] using h

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
