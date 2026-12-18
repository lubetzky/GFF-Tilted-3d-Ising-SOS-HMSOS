-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceAssembly
public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitSelectedRows
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSwitchSum

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget

import Mathlib.Tactic

/-! # Inherited allocations at a past scalar switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- A past chronological switch leaves the current history, source and
pairing entries fixed. Its exact weighted scalar row therefore uses the
inherited child allocations at the same ordered source tests and cutoff. -/
theorem packet9_pastVacuumMass_le_inheritedAllocations
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (mark : Option (Fin (j + 1 + 1))) (hmark : mark ≠ some (Fin.last (j + 1)))
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hG : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M) :
    let d := j + 1
    let P₀ := P.toPrimitive
    let Q₀ := Q.toPrimitive
    let X := mark.elim P₀ (fun i => P₀.replaceBefore Q₀ i.val)
    let Y := mark.elim (P₀.replaceBefore Q₀ 0) (fun i => P₀.replaceBefore Q₀ (i.val + 1))
    let H : Hist d := fun a => X.history a.val
    let s := infraredScale D.shell d
    let ζ := 1 + KernelChart.z H
    let S r (owner : Fin (m + 1) → Fin (r + 1)) k i :=
      packet9InheritedSourcedChildActivity X Y j F κ b τ A owner k i
    let E r (k i : Fin (r + 1)) :=
      inheritedEmptyChildBudget X Y j F κ τ b (M * s) (fun _ => True) k i
    let pins {r} (owner : Fin (m + 1) → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    ζ ≠ 0 → 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 / 2 →
    (∀ r owner k i, i ∈ Set.range owner → S r owner k i < ⊤) →
    (∀ r k i, E r k i < ⊤) →
    packet9RouteBWeightedRootedVacuumMass P Q A κ τ d F mark ≤
    ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1 - θ) * (pins owner : ℝ)) * s ^ (-(2 * θ * (pins owner : ℝ))))) *
      (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        ∏ i, if i ∈ Set.range owner then S r owner k i else E r k i) := by
  intro d P₀ Q₀ X Y H s ζ S E pins hζ ha hS hE
  have hc : X.history d = Y.history d ∧ X.source d = Y.source d ∧
      X.paired d = P₀.paired d ∧ Y.paired d = P₀.paired d := by
    cases mark with
    | none =>
      simp only [X, Y, Option.elim_none, Item5PrimitivePrefix.replaceBefore, Nat.not_lt_zero,
        ite_false, and_self]
    | some i =>
      have hne : i.val ≠ d := fun he => hmark (congrArg some (Fin.ext he))
      have hi : i.val < d := by
        have hh := i.isLt
        unfold d at *
        omega
      simp only [X, Y, Option.elim_some, Item5PrimitivePrefix.replaceBefore, not_lt_of_ge hi.le,
        not_lt_of_ge (Nat.succ_le_of_lt hi), ite_false, and_self]
  have hg : D.item5ShellControl d (X.paired d) κWide c₁ cΓ M := hc.2.2.1.symm ▸ hG
  have hp : X.paired d = Y.paired d := hc.2.2.1.trans hc.2.2.2.symm
  have hrow : packet9RouteBWeightedRootedVacuumMass P Q A κ τ d F mark =
      ∑' r : ℕ, ∑' (c : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5VacuumRootedLabel c m),
        let out := (item5VacuumRootedLabelEquiv c u).symm v
        (∏ i, ‖A i (out.1.val i)‖ₑ) * Item5Observation.weightedVacuumRow X Y d F κ τ false ∅
          (item5VacuumPinnedWord out.1) ⟨⟨r, c⟩, out.2⟩ := by
    cases mark <;> rfl
  rw [hrow]
  refine ENNReal.tsum_le_tsum fun r => ?_
  let l (owner : Fin (m + 1) → Fin (r + 1)) i := (item5AllocationSlots owner i).length
  let B owner k i c := inheritedChildLabelCap X Y j F κ τ b (M * s) 0
    (fun _ => True) k i c (l owner i) (S r owner k i)
  have hlen (owner : Fin (m + 1) → Fin (r + 1)) i : l owner i = 0 ↔ i ∉ Set.range owner := by
    constructor
    · intro hz hi
      obtain ⟨a, ha⟩ := hi
      exact (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)).ne' hz
    · intro hi
      by_contra hn
      obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil _ (fun h => hn (List.length_eq_zero_iff.mpr h))
      exact hi ⟨a.val, a.property⟩
  have hOrd k i := packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget
    X Y j F κ τ b M k i (hE r k i)
  have hsum (owner : Fin (m + 1) → Fin (r + 1)) k i :
      (∑ c ∈ Item5InputComponent.all, B owner k i c) =
        if i ∈ Set.range owner then S r owner k i else E r k i := by
    unfold B
    rw [inheritedChildLabelCap_sum_components X Y j F κ τ b (M * s) 0 hb
      (fun _ => True) k i (l owner i) (S r owner k i)
      (fun _ => (hOrd k i).1) (fun _ => (hOrd k i).2)]
    by_cases hi : i ∈ Set.range owner
    · simp [inheritedAllocatedChildBudget, hi, show l owner i ≠ 0 from fun hz => (hlen owner i).mp hz hi]
    · simp [inheritedAllocatedChildBudget, hi, (hlen owner i).mpr hi, E]
  have hB (owner : Fin (m + 1) → Fin (r + 1)) k i c : B owner k i c < ⊤ := by
    have hc : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
    refine (Finset.single_le_sum (fun _ _ => zero_le) hc :
      B owner k i c ≤ ∑ c ∈ _, B owner k i c).trans_lt ?_
    rw [hsum]
    split
    · exact hS r owner k i ‹_›
    · exact hE r k i
  have h := packet9_vacuumInherited_testedRows_le_selectedAllocations X Y j F hc.1 hc.2.1 hp A
    hb hκ hRate hWide hθ hθ' h₁ hΓ hM hg B hB hζ ha
    (fun owner k i _ => (hOrd k i).1) (fun owner k i _ => (hOrd k i).2)
  refine (h ?_ ?_).trans_eq ?_
  · intro owner k i c hi hsel
    have hzero : (item5AllocationSlots owner i).length = 0 := (hlen owner i).mpr hi
    have hsel' : c ∈ Item5CenteredState.selection D d [] := by
      simpa only [hzero, List.replicate_zero] using hsel
    simp [B, inheritedChildLabelCap, (hlen owner i).mpr hi, hsel', d, s]
  · intro owner k i c hi hsel
    have hn : l owner i ≠ 0 := fun hz => (hlen owner i).mp hz hi
    have hc : c = .regular := by
      have ht : (item5AllocationSlots owner i).length ≠ 0 := hn
      simpa [Item5CenteredState.selection, ← List.length_eq_zero_iff, ht] using hsel
    simpa [B, inheritedChildLabelCap, hn, hc, S, packet9InheritedSourcedChildActivity, d]
  · simp only [hsum, pins, s, d]

end TiltedIsing.Impl.RG.Weak51
end
