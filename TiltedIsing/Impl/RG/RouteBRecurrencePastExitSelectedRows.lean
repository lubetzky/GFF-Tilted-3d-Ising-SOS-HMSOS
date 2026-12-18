-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumInheritedRooted

import TiltedIsing.Impl.RG.RouteBVacuumInheritedCount
import TiltedIsing.Impl.RG.RouteBVacuumInheritedRooted
import Mathlib.Tactic

/-! # Selected component budgets for the inherited scalar allocations -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem selectedWeightedRows_le
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 1) → ENNReal) (hB : ∀ i, B i < ⊤) :
    let keep (_ : Fin (r + 1)) (_ : List (Option ℕ)) := True
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I (d : SourceRGVacuumColorDatum (r + 1)) i :=
      Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let U i := if i = k then packet9RemainderCutoffKernel D F τ (keep i) (X.addressRemainderChange Y J)
      else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i)
        (if i < k then Y.addressRemainder J else X.addressRemainder J)
    let ordinary i := Item5BranchPlacementLabel.emptyChildLabelMass X Y j F κ τ b (M * s) (keep i) k i (c i)
    let ζ := 1 + KernelChart.z H
    let a := Real.sqrt (cΓ / ‖ζ‖) / b
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    ζ ≠ 0 → 4 * a ≤ 1 / 2 →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep i) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (keep i) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, c i ∈ Item5CenteredState.selection D J
      (List.replicate (item5AllocationSlots owner i).length (0, 0)) →
      (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, c i ∈ Item5CenteredState.selection D J
      (List.replicate (item5AllocationSlots owner i).length (0, 0)) →
      packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family,
      ∑' (u : Pt) (z : ∀ i, I d i) (x : P),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let out := (item5VacuumRootedLabelEquiv d u).symm v
        (∏ i, ‖A i (out.1.val i)‖ₑ) *
          Item5Observation.weightedVacuumRow X Y J F κ τ false ∅
            (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩) ≤
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, B i) := by
  intro keep J H s I P U ordinary ζ a p hζ ha hreg hTaylor hordinary hsource
  let selected := ∀ i, c i ∈ Item5CenteredState.selection D J
    (List.replicate (item5AllocationSlots owner i).length (0, 0))
  have hsel (d : SourceRGVacuumColorDatum (r + 1)) (z : ∀ i, I d i) :
      (∀ i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) ↔
        selected := by
    unfold selected Item5CenteredState.selection
    simp only [← List.length_eq_zero_iff, List.length_map, List.length_replicate]
  by_cases hc : selected
  · have hcount := packet9_vacuumInherited_allColors_le X Y j owner c k F keep A
      hb hκ hRate hWide hθ hθ' h₁ hΓ hM hH hΓ' hg B hB hζ ha
      (fun d z => (hsel d z).mpr hc) hreg hTaylor
      (fun i hi => hordinary i hi (hc i)) (fun i hi => hsource i hi (hc i))
    refine le_trans ?_ hcount
    apply ENNReal.tsum_le_tsum
    intro d
    apply Finset.sum_le_sum
    intro h _
    apply ENNReal.tsum_le_tsum
    intro u
    apply ENNReal.tsum_le_tsum
    intro z
    apply ENNReal.tsum_le_tsum
    intro x
    rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass, ite_eq_left ((hsel d z).mpr hc)]
  · have hzero (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (u : Pt) (z : ∀ i, I d i) (x : P) :
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let out := (item5VacuumRootedLabelEquiv d u).symm v
        (∏ i, ‖A i (out.1.val i)‖ₑ) *
          Item5Observation.weightedVacuumRow X Y J F κ τ false ∅
            (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩ = 0 := by
      dsimp only
      rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass, ite_eq_right (fun hh => hc ((hsel d z).mp hh))]
    simp only [hzero, tsum_zero, Finset.sum_const_zero, zero_le]

/-- At each arity, the inherited weighted scalar sum requires child
budgets only on selected components. The other complete component
tuples have zero row mass. -/
theorem packet9_vacuumInherited_testedRows_le_selectedAllocations
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff)
    (hHist : X.history (j + 1) = Y.history (j + 1))
    (hSrc : X.source (j + 1) = Y.source (j + 1)) (hPair : X.paired (j + 1) = Y.paired (j + 1))
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M)
    (B : (Fin (m + 1) → Fin (r + 1)) → Fin (r + 1) → Fin (r + 1) → Item5InputComponent → ENNReal)
    (hB : ∀ owner k i c, B owner k i c < ⊤) :
    let keep (_ : Fin (r + 1)) (_ : List (Option ℕ)) := True
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let U k i := if i = k then packet9RemainderCutoffKernel D F τ (keep i) (X.addressRemainderChange Y J)
      else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i)
        (if i < k then Y.addressRemainder J else X.addressRemainder J)
    let ordinary k i c := Item5BranchPlacementLabel.emptyChildLabelMass X Y j F κ τ b (M * s) (keep i) k i c
    let ζ := 1 + KernelChart.z H
    let a := Real.sqrt (cΓ / ‖ζ‖) / b
    let p (owner : Fin (m + 1) → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    ζ ≠ 0 → 4 * a ≤ 1 / 2 →
    (∀ (owner : Fin (m + 1) → Fin (r + 1)) k i, i ∉ Set.range owner → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep i) k i) κ b s s < ⊤) →
    (∀ (owner : Fin (m + 1) → Fin (r + 1)) k i, i ∉ Set.range owner → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (keep i) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ owner k i c, i ∉ Set.range owner → c ∈ Item5CenteredState.selection D J
      (List.replicate (item5AllocationSlots owner i).length (0, 0)) → (∑' n, ∑ l, ordinary k i c n l) ≤ B owner k i c) →
    (∀ owner k i c, i ∈ Set.range owner → c ∈ Item5CenteredState.selection D J
      (List.replicate (item5AllocationSlots owner i).length (0, 0)) →
      packet9TestedPositiveCoverMass (U k i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B owner k i c) →
    (∑' (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel d m),
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      (∏ a, ‖A a (out.1.val a)‖ₑ) * Item5Observation.weightedVacuumRow X Y J F κ τ false ∅
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩) ≤
      ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
          (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
          ((cΓ / c₁) ^ ((1 - θ) * (p owner : ℝ)) * s ^ (-(2 * θ * (p owner : ℝ))))) *
        (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
          ∏ i, ∑ c ∈ Item5InputComponent.all, B owner k i c) := by
  intro keep J H s U ordinary ζ a p hζ ha hreg hTaylor hordinary hsource
  let test (e : PosWord) := ∏ i, ‖A i ((e.1 :: e.2).getD i.val (0, 0))‖ₑ
  have ht {u : Pt} (v : Item5PinnedSources m u) :
      test (item5VacuumPinnedWord v) = ∏ i, ‖A i (v.val i)‖ₑ := by
    unfold test
    rw [item5VacuumPinnedWord_cons]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (show i.val < (List.ofFn v.val).length by
      simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  have hgroup := packet9_testedVacuumRows_eq_inheritedGroups_of_current
    (r := r) (m := m) X Y J hHist hSrc hPair F κ τ false ∅ test
  simp only [ht] at hgroup
  rw [hgroup]
  refine Finset.sum_le_sum fun owner _ => Finset.sum_le_sum fun k _ => ?_
  let C := ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1 - θ) * (p owner : ℝ)) * s ^ (-(2 * θ * (p owner : ℝ)))))
  let K := ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)
  calc
    _ ≤ ∑' c : Fin (r + 1) → Item5InputComponent, C * (K * ∏ i, B owner k i (c i)) := by
      apply ENNReal.tsum_le_tsum
      intro c
      exact selectedWeightedRows_le X Y j owner c k F A
        hb hκ hRate hWide hθ hθ' h₁ hΓ hM hHist.symm hSrc.symm hg (fun i => B owner k i (c i))
        (fun i => hB owner k i (c i)) hζ ha
        (fun i => hreg owner k i) (fun i => hTaylor owner k i)
        (fun i => hordinary owner k i (c i)) (fun i => hsource owner k i (c i))
    _ = _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [Item5BranchPlacementLabel.inheritedChildLabelCap_tsum_componentProduct
        (fun _ i c => B owner k i c) (fun _ => false)]

end TiltedIsing.Impl.RG.Weak51
end
