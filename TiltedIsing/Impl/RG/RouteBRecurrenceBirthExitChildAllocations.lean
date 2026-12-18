-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildColours
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitKinds

import TiltedIsing.Impl.RG.RouteBVacuumInheritedRooted
import Mathlib.Tactic

/-! # Sum the selected components of the scalar child birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The child-marked scalar sum counts the selected child's normalized
birth activity and the untouched components on their own cursor. -/
theorem packet9_vacuumChildBirth_le_allocations
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) :
    let J := j+1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J+1)
    let Z {r : ℕ} (k i : Fin (r+1)) := if i < k then Y else X
    let s := infraredScale D.shell J
    let H (T : Item5PrimitivePrefix D) : Hist J := fun a => T.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let U r (k i : Fin (r+1)) := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (H (Z k i)) ((Z k i).source J) F τ (fun _ => True) ((Z k i).addressRemainder J)
    let ordinary r (k i : Fin (r+1)) c := if i = k then
      emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M*s) (fun _ => True) c
      else emptyChildLabelMass (Z k i) (Z k i) j F κ τ b (M*s) (fun _ => True) k i c
    let S r (owner : Fin (m+1) → Fin (r+1)) k i :=
      packet9TestedPositiveCoverMass (U r k i) (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s
    let E r (k i : Fin (r+1)) :=
      ∑ c ∈ Item5CenteredState.selection D J [], ∑' n, ∑ l, ordinary r k i c n l
    let a := (17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)
    let p r (owner : Fin (m+1) → Fin (r+1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    D.item5ShellControl J (X.paired J) κWide c₁ cΓ M →
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 → 4 * a ≤ 1 / 2 →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤ →
    (∀ (r : ℕ) (k i : Fin (r+1)), i ≠ k → Item5OrdinaryRow.mass
      ((Z k i).inheritedOrdinaryRegularRows (Z k i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ (r : ℕ) (k i : Fin (r+1)), i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (Z k i).inheritedTaylorChild (Z k i) J F τ (fun _ => True) k i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r owner k i, i ∈ Set.range owner → S r owner k i < ⊤) →
    (∀ r (k i : Fin (r+1)), E r k i < ⊤) →
    packet9RouteBLastVacuumMassByMark P Q J F A κ τ false ≤
      ∑' r, ∑ owner, ∑ k, ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1-θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ))))) *
        (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1/2 : ℝ)^r) *
          ∏ i, if i ∈ Set.range owner then S r owner k i else E r k i) := by
  intro J X Y Z s H ζ ξ U ordinary S E a p hScaled hζ hξ hmax hReserve hMarked hReg hTaylor hS hE
  rw [packet9_lastVacuumChildMass_eq_componentSum]
  apply ENNReal.tsum_le_tsum
  intro r
  apply Finset.sum_le_sum
  intro owner _
  apply Finset.sum_le_sum
  intro k _
  let allowed i := Item5CenteredState.selection D J (List.replicate (item5AllocationSlots owner i).length (0, 0))
  have hsel (d : SourceRGVacuumColorDatum (r+1))
      (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (i : Fin (r+1)) (c : Item5InputComponent) :
      c ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2) ↔ c ∈ allowed i := by
    simp only [allowed, Item5CenteredState.selection, ← List.length_eq_zero_iff,
      List.length_map, List.length_replicate]
  have hallowed i : allowed i =
      if i ∈ Set.range owner then {.regular} else Item5CenteredState.selection D J [] := by
    by_cases hi : i ∈ Set.range owner
    · obtain ⟨t, ht⟩ := hi
      have hn := (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨t, ht⟩)).ne'
      have hlist : List.replicate (item5AllocationSlots owner i).length ((0, 0) : CoefficientRgEdge) ≠ [] := by
        intro h
        exact hn (by simpa only [List.length_replicate, List.length_nil] using congrArg List.length h)
      simp only [allowed, ite_eq_left (show i ∈ Set.range owner from ⟨t, ht⟩),
        Item5CenteredState.selection, hlist, and_false, ite_false]
    · have hn : item5AllocationSlots owner i = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t _
        exact hi ⟨t.val, t.property⟩
      simp [allowed, hi, hn]
  let B i c := if c ∈ allowed i then
    if i ∈ Set.range owner then S r owner k i else ∑' n, ∑ l, ordinary r k i c n l else 0
  have hall c : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
  have hsum i : (∑ c ∈ Item5InputComponent.all, B i c) =
      if i ∈ Set.range owner then S r owner k i else E r k i := by
    unfold B
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (fun c _ => hall c)]
    by_cases hi : i ∈ Set.range owner
    · simp [hallowed, hi]
    · simp [hallowed, hi, E]
  have hB c i : B i c < ⊤ := by
    refine (Finset.single_le_sum (f := B i) (fun _ _ => zero_le) (hall c)).trans_lt ?_
    rw [hsum]
    split_ifs with hi
    · exact hS r owner k i hi
    · exact hE r k i
  let price := ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1-θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))))
  let cost := ENNReal.ofReal ((c₁ / cΓ) ^ r * (1/2 : ℝ)^r)
  calc
    _ ≤ ∑' c : Fin (r+1) → Item5InputComponent, price * (cost * ∏ i, B i (c i)) := by
      apply ENNReal.tsum_le_tsum
      intro c
      by_cases hc : ∀ i, c i ∈ allowed i
      · have h := packet9_vacuumChildBirth_allColors_le P.toPrimitive Q.toPrimitive j owner c k F A
          hb hκ hRate hWide hθ hθ' h₁ hΓ hM hScaled hζ hξ hmax hReserve
          (fun d z i => (hsel d z i (c i)).mpr (hc i))
          (fun _ _ _ => hMarked) (fun i _ => hReg r k i) (fun i _ => hTaylor r k i)
          (fun i => B i (c i)) (fun i => hB (c i) i)
          (fun i hi => by simp only [B, ite_eq_left (hc i), ite_eq_right hi]; exact le_rfl)
          (fun i hi => by simp only [B, ite_eq_left (hc i), ite_eq_left hi]; exact le_rfl)
        refine le_trans ?_ h
        apply ENNReal.tsum_le_tsum
        intro d
        apply Finset.sum_le_sum
        intro h _
        refine ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun x => ?_
        dsimp only
        rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass]
        rw [ite_eq_left (fun i => (hsel d z i (c i)).mpr (hc i))]
      · refine le_trans (le_of_eq ?_) zero_le
        refine ENNReal.tsum_eq_zero.mpr fun d => Finset.sum_eq_zero fun h _ => ?_
        refine ENNReal.tsum_eq_zero.mpr fun u => ENNReal.tsum_eq_zero.mpr fun z =>
          ENNReal.tsum_eq_zero.mpr fun x => ?_
        dsimp only
        rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass,
          ite_eq_right (fun h => hc (fun i => (hsel d z i (c i)).mp (h i)))]
    _ = _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [inheritedChildLabelCap_tsum_componentProduct (fun _ => B) (fun _ => false)]
      simp_rw [hsum]
      rfl

end TiltedIsing.Impl.RG.Weak51
end
