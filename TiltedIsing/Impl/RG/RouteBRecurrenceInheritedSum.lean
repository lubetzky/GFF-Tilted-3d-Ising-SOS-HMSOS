-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInherited

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.RouteBFieldInheritedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # Sum the tested inherited branch over its ordered allocations -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem inheritedColumnSeries_le {m : ℕ}
    (I : ∀ r, (Fin (m + 1) → Fin (r + 2)) → (Fin (r + 2) → Item5InputComponent) →
      Fin (r + 2) → Type)
    (row : ∀ r owner c k, I r owner c k → Pt → ENNReal) (O : ENNReal)
    (C : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Fin (r + 2) →
      Item5InputComponent → ENNReal)
    (hC : ∀ r owner c k, O * (∑' v, ∑' u, row r owner c k v u) ≤
      C r owner k * ∏ i, B r owner k i (c i)) :
    O * (∑' r, ∑' owner, ∑' c, ∑' k, ∑' v, ∑' u, row r owner c k v u) ≤
      ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2),
        C r owner k * ∏ i, ∑ c ∈ Item5InputComponent.all, B r owner k i c := by
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun owner _ => ?_
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_le_sum fun k _ => ?_
  calc
    _ ≤ ∑' c : Fin (r + 2) → Item5InputComponent, C r owner k * ∏ i, B r owner k i (c i) :=
      ENNReal.tsum_le_tsum fun c => by
        simpa only [ENNReal.tsum_mul_left] using hC r owner c k
    _ = _ := by
      rw [ENNReal.tsum_mul_left,
        inheritedChildLabelCap_tsum_componentProduct (fun _ i c => B r owner k i c) (fun _ => false)]

/-- The original tested branch cutoff is bounded by the sum of its
fixed-allocation column bounds, at the incoming spatial scale. -/
theorem packet9_testedInheritedBranch_le_of_columnBounds
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (birth : Option ℕ) (hbirth : ∀ k, birth = some k → k < j)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i,
      Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (C : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → Fin (r + 2) →
      Item5InputComponent → ENNReal) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let U := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
      F W κ b s t
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    (∀ r owner c k,
      O * (∑' v, ∑' u, packet9InheritedGroupedColumnMass X Y j pivot owner c k A R v u) ≤
        C r owner k * ∏ i, B r owner k i (c i)) →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U)
      A κ b t ≤ ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2),
        C r owner k * ∏ i, ∑ c ∈ Item5InputComponent.all, B r owner k i c := by
  intro X Y s t W U R O hC
  have hcover := packet9_testedInheritedBranchCover_le_grouped P Q j birth hbirth pivot A F (τ := τ) hκ hb
  let I r owner c k := InheritedFixedAllocationColumn (m := m) X Y j (pivot r) owner c k
  let row (r) (owner) (c) (k) (v : I r owner c k) (u : Pt) :=
    packet9InheritedGroupedColumnMass X Y j pivot owner c k A R v u
  have hsum := inheritedColumnSeries_le I row O C B hC
  exact hcover.trans hsum

/-- Bound the entire tested inherited branch using sourced and ordinary
child activities. The component sum charges a sourced child once and
keeps the local ordinary activity only on unmarked siblings. -/
theorem packet9_testedInheritedBranch_le_of_childActivities
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (birth : Option ℕ) (hbirth : ∀ k, birth = some k → k < j + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    {κ b τ κWide c₁ cΓ M θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) :
    let J := j + 1
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell J
    let t := s / 2
    let H : Hist J := fun a => X.history a.val
    let ζ := 1 + KernelChart.z H
    let S r (owner : Fin (m + 1) → Fin (r + 2)) k i :=
      let U := if i = k then packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainderChange Y J)
        else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (fun _ => True)
          (if i < k then Y.addressRemainder J else X.addressRemainder J)
      packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    let E r (k i : Fin (r + 2)) :=
      inheritedEmptyChildBudget X Y j F κ τ b (M * s) (fun _ => True) k i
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
    (∀ r (k i : Fin (r + 2)), Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ r (k i : Fin (r + 2)), D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (fun _ => True) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r owner k i, i ∈ Set.range owner → S r owner k i < ⊤) →
    (∀ r k i, E r k i < ⊤) →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
      (X.sourceWickAddresses Y J false)) A κ b t ≤
      ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2),
        C r owner * ∏ i, if i ∈ Set.range owner then S r owner k i else E r k i := by
  intro J X Y s t H ζ S E C hg hz hr hreg hTaylor hS hE
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) i := (item5AllocationSlots owner i).length
  let B r owner k i c := inheritedChildLabelCap X Y j F κ τ b (M * s) 0
    (fun _ => True) k i c (l r owner i) (S r owner k i)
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
  have hsum r (owner : Fin (m + 1) → Fin (r + 2)) k i :
      (∑ c ∈ Item5InputComponent.all, B r owner k i c) =
        if i ∈ Set.range owner then S r owner k i else E r k i := by
    unfold B
    rw [inheritedChildLabelCap_sum_components X Y j F κ τ b (M * s) 0 hb
      (fun _ => True) k i (l r owner i) (S r owner k i)
      (fun _ => hreg r k i) (fun _ => hTaylor r k i)]
    by_cases hi : i ∈ Set.range owner
    · simp [inheritedAllocatedChildBudget, hi, (hlen r owner i).mpr hi]
    · have he : l r owner i = 0 := not_ne_iff.mp (mt (hlen r owner i).mp hi)
      simp [inheritedAllocatedChildBudget, hi, he, E]
  have hB r (owner : Fin (m + 1) → Fin (r + 2)) k i c : B r owner k i c < ⊤ := by
    have hc : c ∈ Item5InputComponent.all := by cases c <;> simp [Item5InputComponent.all]
    refine (Finset.single_le_sum (fun _ _ => zero_le) hc : B r owner k i c ≤ ∑ c ∈ _, B r owner k i c).trans_lt ?_
    rw [hsum]
    split
    · exact hS r owner k i ‹_›
    · exact hE r k i
  have hcurrent := P.inheritedCursors_current Q J birth hbirth
  have hbranch := packet9_testedInheritedBranch_le_of_columnBounds P Q J birth hbirth pivot A F
    (τ := τ) hκ hb.le (fun r owner _ => C r owner) B
  rw [show infraredScale D.shell (J + 1) = t from infraredScale_succ D.shell J] at hbranch
  refine (hbranch ?_).trans ?_
  · intro r owner c k
    have hh := packet9_groupedInherited_testedColumns_le_of_coverBounds X Y j pivot owner c k
      first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hcurrent.1.symm hcurrent.2.1.symm
      hg (fun i => B r owner k i (c i)) (fun i => hB r owner k i (c i))
      hz hr
    have ho i (hi : i ∉ Set.range owner) (hc : c i ∈ Item5CenteredState.selection D J []) :
        (∑' n, ∑ a, emptyChildLabelMass X Y j F κ τ b (M * s) (fun _ => True) k i (c i) n a) ≤
          B r owner k i (c i) := by
      have he : l r owner i = 0 := not_ne_iff.mp (mt (hlen r owner i).mp hi)
      simp [B, inheritedChildLabelCap, he, hc, J]
    have hp i (hi : i ∈ Set.range owner) (hc : c i = .regular) :
        S r owner k i ≤ B r owner k i (c i) := by
      simp [B, inheritedChildLabelCap, (hlen r owner i).mpr hi, hc]
    have he := hh ho hp (fun i _ => hreg r k i) (fun i _ => hTaylor r k i)
    simpa only [C, mul_assoc] using he
  · simp only [hsum, le_refl]

end TiltedIsing.Impl.RG.Weak51
end
