-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedColor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget

/-! # Sum the tested untouched branch over its ordered allocations -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

section

variable {D : KernelChart} {m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    {κ b τ κWide c₁ cΓ M θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)

include pivot hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM

/-- Bound the entire tested untouched branch using sourced and ordinary
child activities. The component sum charges a sourced child once and
keeps the local ordinary activity on the source-free siblings. -/
theorem packet9_testedUntouchedBranch_le_of_childActivities :
    let J := j + 1
    let s := infraredScale D.shell J
    let t := s / 2
    let H : Hist J := fun a => X.history a.val
    let ζ := 1 + KernelChart.z H
    let S r (owner : Fin (m + 1) → Fin (r + 2)) i :=
      let U := packet9SourcedCutoffInput (D := D) H (X.source J) F τ (fun _ => True) (X.addressRemainder J)
      packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    let E r (k i : Fin (r + 2)) :=
      inheritedEmptyChildBudget X X j F κ τ b (M * s) (fun _ => True) k i
    let C r (owner : Fin (m + 1) → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))) *
      (ENNReal.ofReal (item5InheritedAllocationFactor (first :: rest)
        (owner ∘ Fin.cast (congrArg (· + 1) hw))) *
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)))
    D.item5ShellControl J (X.paired J) κWide c₁ cΓ M →
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ r (k i : Fin (r + 2)), i ≠ k → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ r (k i : Fin (r + 2)), i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild X J F τ (fun _ => True) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r owner i, i ∈ Set.range owner → S r owner i < ⊤) →
    (∀ r k i, i ≠ k → E r k i < ⊤) →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
      (X.unchangedWickAddresses J false)) A κ b t ≤
      ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2),
        C r owner * ∏ i, if i ∈ Set.range owner then S r owner i else E r (owner 0) i := by
  intro J s t H ζ S E C hg hz hr hreg hTaylor hS hE
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) i := (item5AllocationSlots owner i).length
  let B r owner k i c := inheritedChildLabelCap X X j F κ τ b (M * s) 0
    (fun _ => True) k i c (l r owner i) (S r owner i)
  have hlen r (owner : Fin (m + 1) → Fin (r + 2)) i : l r owner i ≠ 0 ↔ i ∈ Set.range owner := by
    constructor
    · intro hn
      have hne : item5AllocationSlots owner i ≠ [] := fun he => hn (List.length_eq_zero_iff.mpr he)
      obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨v.val, v.property⟩
    · rintro ⟨v, hv⟩ hn
      have hm := item5AllocationSlots_mem owner i ⟨v, hv⟩
      rw [List.length_eq_zero_iff.mp hn] at hm
      exact List.not_mem_nil hm
  have hne r (owner : Fin (m + 1) → Fin (r + 2)) i (hi : i ∉ Set.range owner) : i ≠ owner 0 :=
    fun h => hi ⟨0, h.symm⟩
  have hsum r (owner : Fin (m + 1) → Fin (r + 2)) i :
      (∑ c ∈ Item5InputComponent.all, B r owner (owner 0) i c) =
        if i ∈ Set.range owner then S r owner i else E r (owner 0) i := by
    have hz (he : l r owner i = 0) : i ≠ owner 0 :=
      hne r owner i (fun hm => (hlen r owner i).mpr hm he)
    unfold B
    rw [inheritedChildLabelCap_sum_components X X j F κ τ b (M * s) 0 hb
      (fun _ => True) (owner 0) i (l r owner i) (S r owner i)
      (fun he => hreg r (owner 0) i (hz he)) (fun he => hTaylor r (owner 0) i (hz he))]
    by_cases hi : i ∈ Set.range owner
    · simp [inheritedAllocatedChildBudget, hi, (hlen r owner i).mpr hi]
    · have he : l r owner i = 0 := not_ne_iff.mp (mt (hlen r owner i).mp hi)
      simp [inheritedAllocatedChildBudget, hi, he, E]
  have hB r (owner : Fin (m + 1) → Fin (r + 2)) i c : B r owner (owner 0) i c < ⊤ := by
    have hc : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
    refine (Finset.single_le_sum (fun _ _ => zero_le) hc : B r owner (owner 0) i c ≤ ∑ c ∈ _, B r owner (owner 0) i c).trans_lt ?_
    rw [hsum]
    split
    · exact hS r owner i ‹_›
    · exact hE r (owner 0) i (hne r owner i ‹_›)
  have hcover := packet9_testedUntouchedBranchCover_le_grouped X J A pivot F (τ := τ) hκ hb.le
  rw [show infraredScale D.shell (J + 1) = t from infraredScale_succ D.shell J] at hcover
  refine hcover.trans ?_
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.tsum_sigma', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun owner _ => ?_
  let k := owner 0
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' c : Fin (r + 2) → Item5InputComponent, C r owner * ∏ i, B r owner k i (c i) := by
      refine ENNReal.tsum_le_tsum fun c => ?_
      have hh := packet9_groupedUntouched_testedColumns_le_of_coverBounds X j pivot owner c
        first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM
        hg (fun i => B r owner k i (c i)) (fun i => hB r owner i (c i))
        hz hr
      have ho i (hi : i ∉ Set.range owner) (hc : c i ∈ Item5CenteredState.selection D J []) :
          (∑' n, ∑ a, emptyChildLabelMass X X j F κ τ b (M * s) (fun _ => True) k i (c i) n a) ≤
            B r owner k i (c i) := by
        have he : l r owner i = 0 := not_ne_iff.mp (mt (hlen r owner i).mp hi)
        simp [B, inheritedChildLabelCap, he, hc, J]
      have hp i (hi : i ∈ Set.range owner) (hc : c i = .regular) :
          S r owner i ≤ B r owner k i (c i) := by
        simp [B, inheritedChildLabelCap, (hlen r owner i).mpr hi, hc]
      have he := hh ho hp (fun i hi => hreg r k i (hne r owner i hi))
        (fun i hi => hTaylor r k i (hne r owner i hi))
      simpa only [C, mul_assoc] using he
    _ = _ := by
      rw [ENNReal.tsum_mul_left,
        inheritedChildLabelCap_tsum_componentProduct (fun _ i c => B r owner k i c) (fun _ => false)]
      simp only [k, hsum]

end

end TiltedIsing.Impl.RG.Weak51
end
