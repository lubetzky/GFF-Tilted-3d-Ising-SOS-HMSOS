-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthEmptySlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthPositiveSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthSiblingSide
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildMarkColorReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthAllocated

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthAllocated
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedActivity
import Mathlib.Tactic

/-! # Scalar child births over every color at a fixed allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- At any positive scalar birth and ordered allocation, sum all histories,
relative placements and free pivots on the original cutoff. The selected
child receives the primitive change at its allocated source order. All
other children use their ordered side, and any child may supply the tag. -/
theorem sum_vacuumChildBirth_le_of_predecessors {D : KernelChart} {r m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (k : Fin (r + 1)) (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M C Δ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : Bool → Fin (r + 1) → ENNReal) :
    let J := j + 1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J + 1)
    let H : Hist J := fun t => X.history t.val
    let K : Hist J := fun t => Y.history t.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let R := M * s
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    let side i := if i < k then Y else X
    let l i := (item5AllocationSlots owner i).length
    let emptyPred flag := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (keep flag)) κ b s s
    let B flag i := birthChildComponentCap X Y j F κ τ b R C Δ M (keep flag) k i (c i) (l i) (pred flag i)
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
      (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y J F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    4 * ((17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 / 2 →
    D.item5ShellControl J (X.paired J) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    ‖(Y.history J).1‖ ≤ 1 →
    (∀ e v w, ‖Y.source J e v w - X.source J e v w‖ ≤ Δ) →
    (∀ i e v w, ‖(side i).source J e v w‖ ≤ C) →
    (∀ flag, l k = 0 → emptyPred flag < ⊤) →
    (∀ flag i, i ≠ k → l i = 0 → Item5OrdinaryRow.mass
      ((side i).inheritedOrdinaryRegularRows (side i) J F τ (keep flag) k i) κ b s s < ⊤) →
    (∀ flag i, i ≠ k → l i = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (side i).inheritedTaylorChild (side i) J F τ (keep flag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ flag i o, l i = o + 1 →
      let V := if i = k then X else side i
      Env (item5RelativeOccurrenceRow (V.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder V J o) F (w flag) κ b s s) (pred flag i)) →
    (∀ flag i, B flag i < ⊤) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x, row d h z x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l i).factorial : ℝ)) *
      ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
      (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) := by
  intro J X Y H K ζ ξ s t R keep w side l emptyPred B row
    hx hy hmax hreserve hg hK hΔ hC hEmpty hReg hTaylor hPred hFinite
  let a : ℝ := 17 / 16
  have ha : 1 ≤ a := by norm_num [a]
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hx)
  have hξ : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hy)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR : 0 ≤ R := mul_nonneg hM hs.le
  let Array := (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal
  let slices (A : Array) (flag : Bool) (i : Fin (r + 1)) :=
    ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family),
      let Z i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
      let n := d.degree i + 2
      ∃ U V : Z i → ENNReal,
        (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * (ENNReal.ofReal (a ^ n) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
        ∀ (z : ∀ i, Z i), (∀ i, c i ∈ Item5CenteredState.selection D J
            ((item5AllocationSlots owner i).map (z i).2)) →
          (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y J d u v F κ τ i (keep flag) ≤ U (z i)) ∧
          ENNReal.ofReal ((parentOrientations X J d owner z c i).elim 1 (fun _ => R)) * U (z i) ≤ V (z i)
  have hArrays (flag : Bool) (i : Fin (r + 1)) : ∃ A : Array,
      (∑' n, ∑ l, A n l) ≤ B flag i ∧ slices A flag i := by
    by_cases hsel : c i ∈ Item5CenteredState.selection D J (List.replicate (l i) (0, 0))
    swap
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h Z n
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z sel => ?_⟩
      exact False.elim (hsel ((birth_selection_of_allocated (D := D) J owner i (z i).2) ▸ sel i))
    by_cases hi : i = k
    · subst i
      by_cases hz : l k = 0
      · let A := emptyBirthSelectedLabelMass X H K F κ τ b R (keep flag) (c k)
        have hm := hEmpty flag hz
        have hXmax : ‖ζ‖ ≤ 2 := hmax.trans (by norm_num)
        have hYmin : (1 / 2 : ℝ) ≤ ‖ξ‖ := (by norm_num : (1 / 2 : ℝ) ≤ 95 / 96).trans hy
        have hA := emptyBirthSelectedLabelMass_sum_le (j := j) X H K F κ τ b R M hb hR hM
          hXmax hYmin hK (keep flag) (c k) le_rfl hm
        refine ⟨A, ?_, ?_⟩
        · have hsub : ξ - ζ = KernelChart.z K - KernelChart.z H := by
            unfold ξ ζ
            ring
          have hselected : c k ∈ Item5CenteredState.selection D (j + 1) (List.replicate 0 (0, 0)) :=
            hz ▸ hsel
          have hsub' : (1 + KernelChart.z (fun u : Fin ((j + 1) + 1) => Y.history u.val)) -
              (1 + KernelChart.z (fun u : Fin ((j + 1) + 1) => X.history u.val)) =
              KernelChart.z K - KernelChart.z H := hsub
          simpa only [A, B, birthChildComponentCap, ite_true, hz, hselected, hsub'] using hA
        · intro d h Z n
          have hnil : item5AllocationSlots owner k = [] := List.length_eq_zero_iff.mp hz
          obtain ⟨U, V, hV, hpoint⟩ := vacuumEmptyBirthChild_labelSlices_of_regularMass
            P Q j d owner k hnil c F κ τ b R hb hR (keep flag) hx hy hmax hm
          refine ⟨U, V, ?_, fun z _ => ?_⟩
          · simpa only [d.length k] using hV
          · let x₀ : {x : Fin (r + 1) → Pt // x (owner 0) = 0} := ⟨0, rfl⟩
            exact ⟨fun x => (hpoint h u z x).1, (hpoint h u z x₀).2⟩
      · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hz
        let E (Z : Item5PrimitivePrefix D) := Env (item5RelativeOccurrenceRow
          (Z.addressRemainder J) (D.item5PositiveAddressTransport.remainder Z J o)
          F (w flag) κ b s s) (pred flag k)
        have hpred : E (if k = k then X else side k) := hPred flag k o ho
        have hEq : (if k = k then X else side k) = X := ite_eq_left rfl
        have hX := (congrArg E hEq).mp hpred
        obtain ⟨A, hA, hlabels⟩ := vacuumPositiveBirthChild_labelSlices_of_predecessor
          P Q J owner k ho F κ τ b Δ hb.le (keep flag) hx hy hmax hΔ hX
        refine ⟨A, ?_, ?_⟩
        · have ho₁ : l k = 1 ↔ o = 0 := by omega
          have hselected : c k ∈ Item5CenteredState.selection D (j + 1) (List.replicate (l k) (0, 0)) :=
            hsel
          simp only [B, birthChildComponentCap, hselected, ite_true, hz, ite_false, ho₁]
          by_cases ht : o = 0 ∧ keep flag []
          · rw [ite_eq_left ht] at hA ⊢
            exact hA
          · rw [ite_eq_right ht] at hA ⊢
            exact hA
        · intro d h Z n
          obtain ⟨U, hU, hpoint⟩ := hlabels d
          refine ⟨U, U, ?_, fun z sel => ?_⟩
          · change (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * (ENNReal.ofReal (a ^ n) *
                ∑ l, if jetKernelOneStepWordColorMask (d.color k) l then A (d.degree k) l else 0)
            have he' : (∑' z, U z) ≤ (ENNReal.ofReal (a ^ n) * ‖ζ⁻¹ ^ (n / 2)‖ₑ) *
                (∑ l, if jetKernelOneStepWordColorMask (d.color k) l then A (d.degree k) l else 0) := hU
            exact he'.trans_eq (by ac_rfl)
          have hword : ((item5AllocationSlots owner k).map (z k).2) ≠ [] := by
            intro hnil
            exact hz (by simpa only [l, List.length_map, List.length_nil] using congrArg List.length hnil)
          have hc : c k = .regular := by
            simpa [Item5CenteredState.selection, hword] using sel k
          refine ⟨fun x => hpoint h c hc u z x, ?_⟩
          have hL : parentOrientations X J d owner z c k = none := by
            unfold parentOrientations
            rw [hc]
            rfl
          simp [hL]
    · let V := side i
      have hxside : (95 / 96 : ℝ) ≤ ‖1 + (V.history J).2‖ := by
        by_cases h : i < k
        · simpa only [V, side, h, ite_true] using (show (95 / 96 : ℝ) ≤ ‖1 + (Y.history J).2‖ from hy)
        · simpa only [V, side, h, ite_false] using (show (95 / 96 : ℝ) ≤ ‖1 + (X.history J).2‖ from hx)
      have hnonzero : 1 + (V.history J).2 ≠ 0 :=
        norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hxside)
      have hscale : ‖ζ‖ ≤ a * ‖1 + (V.history J).2‖ := by
        refine hmax.trans ((show (97 / 96 : ℝ) ≤ a * (95 / 96) by norm_num [a]).trans ?_)
        exact mul_le_mul_of_nonneg_left hxside (zero_le_one.trans ha)
      obtain ⟨A, hA, hlabels⟩ := vacuumBirthSibling_labelSlices_of_predecessor
        X Y j owner c k i hi F κ τ b R C a hb hR ha (keep flag) (pred flag i) hζ hnonzero hscale
        (hC i) (hReg flag i hi) (hTaylor flag i hi) (fun o ho => by
          let E (Z : Item5PrimitivePrefix D) := Env (item5RelativeOccurrenceRow
            (Z.addressRemainder J) (D.item5PositiveAddressTransport.remainder Z J o)
            F (w flag) κ b s s) (pred flag i)
          have hpred : E (if i = k then X else side i) := hPred flag i o ho
          have hEq : (if i = k then X else side i) = side i := ite_eq_right hi
          exact (congrArg E hEq).mp hpred)
      refine ⟨A, hA.trans ?_, ?_⟩
      · unfold B birthChildComponentCap
        rw [ite_eq_left hsel]
        by_cases hz : l i = 0
        · have hz' : (item5AllocationSlots owner i).length = 0 := hz
          rw [ite_eq_left hz, ite_eq_right hi, hz']
        · have hword : (List.replicate (l i) (0, 0) : SourceWord) ≠ [] := by
            intro hn
            exact hz (by simpa only [List.length_replicate, List.length_nil] using congrArg List.length hn)
          have hc : c i = .regular := by simpa [Item5CenteredState.selection, hword] using hsel
          rw [ite_eq_right hz, ite_eq_right hi]
          unfold inheritedChildLabelCap
          rw [ite_eq_right hz, ite_eq_left hc]
          have hzeta : 1 + KernelChart.z (fun u : Fin ((j + 1) + 1) =>
              (if i < k then Y else X).history u.val) = 1 + ((if i < k then Y else X).history J).2 := rfl
          have hcond : (i ≠ k ∧ (item5AllocationSlots owner i).length = 1 ∧ keep flag []) ↔
              l i = 1 ∧ keep flag [] := and_iff_right hi
          rw [hzeta, mul_ite, mul_zero]
          by_cases ht : l i = 1 ∧ keep flag []
          · rw [ite_eq_left (hcond.mpr ht), ite_eq_left ht]
          · rw [ite_eq_right (hcond.not.mpr ht), ite_eq_right ht]
      · intro d h Z n
        obtain ⟨U, V, hV, hpoint⟩ := hlabels d h u
        exact ⟨U, V, hV, fun z sel => hpoint z (sel i)⟩
  choose A hA hlabels using hArrays
  exact sum_vacuumChildMark_le_of_labelSlices X Y J e he owner c k F tags tag u hκ hτ hb
    hc₁ hcΓ hM (fun _ => a) (fun _ => ⟨zero_le_one.trans ha, le_rfl⟩) (zero_le_one.trans ha)
    hg A B hζ hreserve hA hFinite (fun d h flag i => hlabels flag i d h)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
