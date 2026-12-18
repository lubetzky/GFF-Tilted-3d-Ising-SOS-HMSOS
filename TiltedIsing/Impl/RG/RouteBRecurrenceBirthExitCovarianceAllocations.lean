-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceColours
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitKinds

import TiltedIsing.Impl.RG.RouteBVacuumInheritedRooted
import Mathlib.Tactic

/-! # Sum the selected components of the scalar covariance birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- All components of the actual scalar covariance birth reduce to
one tested activity at each sourced child and the selected ordinary
component sum at each unsourced child. -/
theorem packet9_vacuumCovarianceBirth_le_allocations :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M δ θ : ℝ}, 0 < b → 0 ≤ κ + τ →
    (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide → 0 ≤ κWide →
    0 ≤ θ → θ ≤ 1 → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δ →
    D.item5ShellControl (j+1) (P.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.oldPair (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (P.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    D.item5ShellControl (j+1) (Q.toPrimitive.paired (j+1)) κWide c₁ cΓ M →
    P.RelativePairing Q (j+1) κWide c₁ cΓ M δ → 1 + (P.history (j+1)).2 ≠ 0 → 1 + (Q.history (j+1)).2 ≠ 0 →
    let J := j+1
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J+1)
    let s := infraredScale D.shell J
    let H : Hist J := fun a => Y.history a.val
    let U := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (fun _ => True) (Y.addressRemainder J)
    let ordinary r (owner : Fin (m+1) → Fin (r+1)) i c :=
      emptyChildLabelMass Y Y j F κ τ b (M*s) (fun _ => True) (owner 0) i c
    let S r (owner : Fin (m+1) → Fin (r+1)) i :=
      packet9TestedPositiveCoverMass U (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s
    let E r (owner : Fin (m+1) → Fin (r+1)) i :=
      ∑ c ∈ Item5CenteredState.selection D J [], ∑' n, ∑ l, ordinary r owner i c n l
    let ζ := 1 + (Q.history J).2
    let a := Real.sqrt ((max 1 (max ‖1 + (P.history J).2‖ ‖ζ‖) * cΓ) / ‖ζ‖) / b
    let activity := ‖ζ‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    let p r (owner : Fin (m+1) → Fin (r+1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    4 * a ≤ 1 / 4 →
    (∀ (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (i : Fin (r+1)), i ∉ Set.range owner → Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (fun _ => True) (owner 0) i) κ b s s < ⊤) →
    (∀ (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (i : Fin (r+1)), i ∉ Set.range owner →
      D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (fun _ => True) (owner 0) i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r owner i, i ∈ Set.range owner → S r owner i < ⊤) →
    (∀ r owner i, i ∉ Set.range owner → E r owner i < ⊤) →
    packet9RouteBLastVacuumMassByMark P Q J F A κ τ true ≤
      ∑' r, ∑ owner, ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1-θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ))))) *
        (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1/2 : ℝ)^r) *
          (ENNReal.ofReal (C * activity) * ∏ i, if i ∈ Set.range owner then S r owner i else E r owner i)) := by
  obtain ⟨C, hC, hColors⟩ := packet9_vacuumCovarianceBirth_allColors_le
  refine ⟨C, hC, ?_⟩
  intro D m P Q j F A κ τ b κWide c₁ cΓ M δ θ hb hκ hRate hWide hθ hθ' h₁ hΓ hM hδ
    hP hQ hScaledP hScaledQ hPQ hζP hζQ J Y s H U ordinary S E ζ a activity p
    hReserve hReg hTaylor hS hE
  let X := P.toPrimitive.replaceBefore Q.toPrimitive J
  rw [packet9_lastVacuumCovarianceMass_eq_componentSum]
  apply ENNReal.tsum_le_tsum
  intro r
  apply Finset.sum_le_sum
  intro owner _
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
    if i ∈ Set.range owner then S r owner i else ∑' n, ∑ l, ordinary r owner i c n l else 0
  have hall c : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
  have hsum i : (∑ c ∈ Item5InputComponent.all, B i c) =
      if i ∈ Set.range owner then S r owner i else E r owner i := by
    unfold B
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (fun c _ => hall c)]
    by_cases hi : i ∈ Set.range owner
    · simp [hallowed, hi]
    · simp [hallowed, hi, E]
  have hB c i : B i c < ⊤ := by
    refine (Finset.single_le_sum (f := B i) (fun _ _ => zero_le) (hall c)).trans_lt ?_
    rw [hsum]
    split_ifs with hi
    · exact hS r owner i hi
    · exact hE r owner i hi
  let price := ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ / c₁) ^ ((1-θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))))
  let cost := ENNReal.ofReal ((c₁ / cΓ) ^ r * (1/2 : ℝ)^r)
  let gain := ENNReal.ofReal (C * activity)
  calc
    _ ≤ ∑' c : Fin (r+1) → Item5InputComponent, price * (gain * (cost * ∏ i, B i (c i))) := by
      apply ENNReal.tsum_le_tsum
      intro c
      by_cases hc : ∀ i, c i ∈ allowed i
      · have h := hColors P Q j owner c F (fun _ _ => True) A hb hκ hRate hWide hθ hθ' h₁ hΓ hM hδ
          hP hQ hScaledP hScaledQ hPQ hζP hζQ hReserve
          (fun d z i => (hsel d z i (c i)).mpr (hc i)) (hReg r owner) (hTaylor r owner)
          (fun i => B i (c i)) (fun i => hB (c i) i)
          (fun i hi => by simp only [B, ite_eq_left (hc i), ite_eq_right hi]; exact le_rfl)
          (fun i hi => by simp only [B, ite_eq_left (hc i), ite_eq_left hi]; exact le_rfl)
        refine le_trans ?_ h
        apply ENNReal.tsum_le_tsum
        intro d
        apply Finset.sum_le_sum
        intro h _
        refine ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun x => ?_
        refine Finset.sum_le_sum fun v _ => ?_
        dsimp only
        rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass]
        rw [ite_eq_left (fun i => (hsel d z i (c i)).mpr (hc i))]
      · refine le_trans (le_of_eq ?_) zero_le
        refine ENNReal.tsum_eq_zero.mpr fun d => Finset.sum_eq_zero fun h _ => ?_
        refine ENNReal.tsum_eq_zero.mpr fun u => ENNReal.tsum_eq_zero.mpr fun z =>
          ENNReal.tsum_eq_zero.mpr fun x => Finset.sum_eq_zero fun v _ => ?_
        dsimp only
        rw [packet9_testedVacuumRow_eq_parentMass_mul_childMass,
          ite_eq_right (fun h => hc (fun i => (hsel d z i (c i)).mp (h i)))]
    _ = _ := by
      simp only [ENNReal.tsum_mul_left]
      rw [inheritedChildLabelCap_tsum_componentProduct (fun _ => B) (fun _ => false)]
      simp_rw [hsum]
      change _ = price * (cost * (gain * ∏ i, if i ∈ Set.range owner then S r owner i else E r owner i))
      ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
