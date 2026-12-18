-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildAllocation

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import Mathlib.Tactic

/-! # Fixed-allocation bound on the grouped fresh child columns -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Apply the complete colour count to actual grouped child-marked
columns. An ineligible component contributes zero on the same cutoff. -/
theorem packet9_groupedFreshChild_testedColumns_le_of_coverBounds
    {D : KernelChart} {r m : ℕ} (P₀ Q₀ : Item5PrimitivePrefix D) (j : ℕ)
    (pivots : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) ((P₀.replaceBefore Q₀ (j + 1)).paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 2) → ENNReal) (hB : ∀ i, B i < ⊤) :
    let J := j + 1
    let X := P₀.replaceBefore Q₀ J
    let Y := P₀.replaceBefore Q₀ (J + 1)
    let Z i := if i < k then Y else X
    let K (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let H : Hist J := K X
    let s := infraredScale D.shell J
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z (K Y)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let U i := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let ordinary i := if i = k then emptyBirthSelectedLabelMass X H (K Y) F κ τ b (M * s)
      (fun _ => True) (c i) else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M * s)
        (fun _ => True) k i (c i)
    let R := item5RelativeOccurrenceRow (X.sourceWickAddresses Y J false)
      (D.item5PositiveAddressTransport.wick X Y J false m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let pin := ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ i ∉ Set.range owner, c i ∈ Item5CenteredState.selection D J [] →
      (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, c i = .regular → packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (k ∉ Set.range owner → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    O * (∑' v, ∑' u, packet9InheritedGroupedColumnMass X Y J pivots owner c k A R v u) ≤
      pin * (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) *
          (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, B i)) := by
  intro J X Y Z K H s t ζ ξ p word alloc U ordinary R O pin hlo hmax hξlo hξmax hr ho hs hselMass hreg
  let I (d : JetKernelOneStepColorDatum (r + 2)) i :=
    Item5ChildAllocation (L := JetLeg) d.family (pivots r d) owner i
  let selected (i : Fin (r + 2)) :=
    Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (fun _ => first))
  have hsel (d : JetKernelOneStepColorDatum (r + 2)) (z : ∀ i, I d i) (i : Fin (r + 2)) :
      Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2) = selected i := by
    simp only [selected, Item5CenteredState.selection, List.map_eq_nil_iff]
  by_cases hc : ∀ i, c i ∈ selected i
  · have ho' i (hi : i ∉ Set.range owner) : (∑' n, ∑ l, ordinary i n l) ≤ B i := by
      apply ho i hi
      have hnil : item5AllocationSlots owner i = [] := by
        by_contra hn
        obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ hn
        exact hi ⟨v.val, v.property⟩
      simpa only [selected, hnil, List.map_nil] using hc i
    have hs' i (hi : i ∈ Set.range owner) : packet9TestedPositiveCoverMass (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i := by
      apply hs i hi
      obtain ⟨v, hv⟩ := hi
      have hn : item5AllocationSlots owner i ≠ [] :=
        List.ne_nil_of_mem (item5AllocationSlots_mem owner i ⟨v, hv⟩)
      simpa [selected, Item5CenteredState.selection, hn] using hc i
    have hc' := packet9_freshChild_testedColumns_le_of_coverBounds P₀ Q₀ j pivots
      owner c k first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg B hB
      hlo hmax hξlo hξmax hr (fun d z i => (hsel d z i).symm ▸ hc i) ho' hs' hselMass hreg
    exact (packet9_inheritedGroupedColumnSum_eq_counted X Y J pivots owner c k A R O).trans_le hc'
  · have hzero (a : InheritedFixedAllocationColumn X Y J (pivots r) owner c k) (u : Pt) :
        packet9InheritedGroupedColumnMass X Y J pivots owner c k A R a u = 0 := by
      obtain ⟨d, π, h, z, x, w⟩ := a
      rw [packet9_inheritedGroupedColumnMass_eq_counted]
      let v : Item5BranchRootedLabel d.family m (pivots r d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      have hv : ¬ ∀ i, v.2.2.2.1.1 i ∈ Item5CenteredState.selection D J
          ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2) := by
        intro hV
        exact hc fun i => hsel d z i ▸ hV i
      have hh := originalColumn_row_eq_zero_of_unselectedComponent X Y J d (pivots r d) v hv
        F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u w
      unfold packet9InheritedCountedColumnMass
      change R u (originalColumn X Y J d ((rootedEquiv (u := 0) (pivots r d)).symm v) w) * _ = 0
      rw [show R u (originalColumn X Y J d ((rootedEquiv (u := 0) (pivots r d)).symm v) w) = 0 from hh,
        zero_mul]
    simp only [hzero, tsum_zero, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51
end
