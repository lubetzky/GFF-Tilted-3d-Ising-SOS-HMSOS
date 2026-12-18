-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialLabelBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedLabelCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointAllocation

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointAllocation
import Mathlib.Tactic

/-! # The original vacuum cutoff at a fixed initial endpoint allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- For every ordered allocation and selected endpoint, sum the complete
vacuum rows at shell zero. The degree reserve and ordinary smallness
count can subsequently be used on the same arrays for every arity. -/
theorem sum_initialVacuumChildAllocation_le_of_endpointBounds {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (hXt : SourceTranslation D.p X.initial) (hYt : SourceTranslation D.p Y.initial)
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ κWide τ b ρ c₁ cΓ M δ q Cend aIn : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hreserve : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → none ∈ tags →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y →
      item5EndpointMass (Item5Expansion.positiveWords Z.initial) κWide b s ρ ≤ ENNReal.ofReal Cend) →
    wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn →
    item5EndpointMass (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κWide b s ρ ≤ ENNReal.ofReal aIn →
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let l i := (item5AllocationSlots owner i).length
    let B flag i := initialEndpointChildCap k i (l i) ρ
      (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) (keep flag)
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
      (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, fun _ => .regular, .inl k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y 0 F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x, row d h z x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l i).factorial : ℝ)) *
      ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
      (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) := by
  intro s t hOrd hTag hEnd hDiff hDiffSource keep l B row
  let Z (i : Fin (r + 1)) := if i < k then Y else X
  let C (i : Fin (r + 1)) := if i = k then ENNReal.ofReal aIn else ENNReal.ofReal Cend
  let changed (i : Fin (r + 1)) := decide (i = k)
  have hZ (i : Fin (r + 1)) : Z i = X ∨ Z i = Y := by unfold Z; split <;> simp
  have hZt (i : Fin (r + 1)) : SourceTranslation D.p (Z i).initial := by
    rcases hZ i with hi | hi <;> rw [hi] <;> assumption
  have hC (i : Fin (r + 1)) : item5EndpointMass (if changed i then
        item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial)
      else Item5Expansion.positiveWords (Z i).initial) κWide b s ρ ≤ C i := by
    by_cases hi : i = k
    · simpa only [C, changed, hi, decide_true, ite_true] using hDiffSource
    · simpa only [C, changed, hi, decide_false, Bool.false_eq_true, ite_false] using hEnd (Z i) (hZ i)
  choose A hA hlabel using fun flag i =>
    initialChild_labelSlices_of_endpointBounds X Y (Z i) hX hY hXt hYt (hZt i)
      (changed i) owner i F hκ hb.le hρ hτ hwide (keep flag) (C i) (hC i)
  have hB (flag : Bool) (i : Fin (r + 1)) : (∑' n, ∑ l, A flag i n l) ≤ B flag i := by
    refine (hA flag i).trans ?_
    dsimp only [B, initialEndpointChildCap, C, changed]
    by_cases hl : l i = 0
    · change (if l i = 0 then _ else _) ≤ _
      rw [if_pos hl, if_pos hl]
      by_cases hi : i = k
      · simp only [hi, decide_true, ite_true]
        split_ifs <;> first | exact hDiff | exact le_rfl
      · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
        by_cases hp : keep flag [none]
        · rw [if_pos hp, if_pos hp]
          cases flag
          · rw [if_pos (show keep false [] from by simp [keep])]
            exact hOrd (Z i) (hZ i)
          · rw [if_neg (show ¬ keep true [] from by simp [keep])]
            exact hTag (Z i) (hZ i) (by simpa [keep] using hp)
        · rw [if_neg hp, if_neg hp]
    · by_cases hk : keep flag [] <;> simp [l, hl, hk]
  have hfinite flag i : (∑' n, ∑ l, A flag i n l) < ⊤ :=
    (hB flag i).trans_lt (initialEndpointChildCap_lt_top k i (l i) hρ ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (keep flag))
  have hz : 1 + (X.history 0).2 = 1 := by rw [hX, add_zero]
  have hstep := sum_inheritedAllocation_le_of_labelSlices X Y 0 e he owner (fun _ => .regular)
    k F tags tag u hκ hτ hb hc₁ hcΓ hM hg A (by rw [hz]; exact one_ne_zero)
    (by simpa only [hz, norm_one, div_one] using hreserve) hfinite (by
      intro d h flag i L
      obtain ⟨U, hU, hpoint⟩ := hlabel flag i d
      refine ⟨U, U, ?_, ?_⟩
      · simpa only [hz, inv_one, one_pow, enorm_one, one_mul] using hU
      · intro z _
        have hreq : Item5WickMark.initialRequestFamily (h := h) (.inl k) X Y i =
            (if changed i then X.addressRemainderChange Y 0 else (Z i).addressRemainder 0) := by
          by_cases hi : i = k <;>
            simp only [hi, changed, Z, decide_true, decide_false, Bool.false_eq_true, ite_true,
              ite_false, Item5WickMark.initialRequestFamily]
        refine ⟨fun x => hpoint h (.inl k) hreq _ rfl u z x, ?_⟩
        change ENNReal.ofReal 1 * U (z i) ≤ U (z i)
        rw [ENNReal.ofReal_one, one_mul])
  refine hstep.trans (mul_le_mul_right ?_ _)
  cases tag
  · simpa only [Bool.false_eq_true, ite_false] using
      (Finset.prod_le_prod (s := Finset.univ) fun i _ => hB false i)
  · simpa only [ite_true] using
      (Finset.sum_le_sum (s := Finset.univ) fun p _ =>
        Finset.prod_le_prod (s := Finset.univ) fun i _ => hB (i == p) i)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
