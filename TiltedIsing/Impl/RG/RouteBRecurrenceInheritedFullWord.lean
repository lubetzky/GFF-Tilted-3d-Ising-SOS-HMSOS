-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSwitchSum

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedChildCaps
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinary

/-! # Full-word allocations in the inherited branching series -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem testedCoverMass_fullAllocation {m r : ℕ}
    (owner : Fin m → Fin r) (i : Fin r) (hfull : (item5AllocationSlots owner i).length = m)
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    packet9TestedPositiveCoverMass U (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s =
      packet9TestedPositiveCoverMass U A κ b s := by
  have hmono : StrictMono (fun j : Fin m =>
      (item5AllocationSlotsEquiv owner i (Fin.cast hfull.symm j)).val) :=
    (packet9_item5AllocationSlots_strictMono owner i).comp (Fin.castOrderIso hfull.symm).strictMono
  have hslot (j : Fin (item5AllocationSlots owner i).length) :
      (item5AllocationSlotsEquiv owner i j).val = Fin.cast hfull j := by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hmono.apply_eq (x := Fin.cast hfull j)
  simp_rw [hslot]
  have hcast {n : ℕ} (h : n = m) :
      packet9TestedPositiveCoverMass U (fun j => A (Fin.cast h j)) κ b s =
        packet9TestedPositiveCoverMass U A κ b s := by subst n; rfl
  exact hcast hfull

private theorem fullAllocation_range {m r : ℕ} (hm : 0 < m)
    (owner : Fin m → Fin r) (k : Fin r) (hfull : (item5AllocationSlots owner k).length = m) :
    ∀ i, i ∈ Set.range owner ↔ i = k := by
  have ho (i : Fin m) : owner i = k := by
    by_contra hne
    have hz := allocationLength_eq_zero_of_full owner hfull hne
    have hpos := List.length_pos_of_mem (item5AllocationSlots_mem owner (owner i) ⟨i, rfl⟩)
    exact (Nat.ne_of_gt hpos) hz
  intro i
  constructor
  · rintro ⟨p, rfl⟩
    exact ho p
  · rintro rfl
    exact ⟨⟨0, hm⟩, ho _⟩

/-- With the full source word on the marked child, the chronological sum
uses the incoming marked mass once and keeps all ordinary siblings. -/
theorem packet9_inheritedFullMarkedProduct_sum_le_of_ordinaryCaps
    {D : KernelChart} {m r : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (hfull : (item5AllocationSlots owner k).length = m + 1)
    {κ τ b M : ℝ} (hb : 0 ≤ b) (δOrd : ENNReal) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Y t.val)
    let R (u : Option (Fin (j + 1))) := X.replaceBefore Y (u.elim 0 (fun t => t.val + 1))
    let E u i := inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
    (∀ u i, i ≠ k → E u i ≤ δOrd) →
    (∑ u, ∏ i, if i ∈ Set.range owner then
      packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i) ≤
    packet9RouteBTailIncomingMass Q P A F κ b τ (j + 1) none * δOrd ^ (r + 1) := by
  intro X Y s L R E hE
  let B u i := if i ∈ Set.range owner then
    packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i
  have hr := fullAllocation_range (Nat.succ_pos m) owner k hfull
  have h := packet9_testedInheritedSwitchProducts_le Q P A F hb (κ := κ) (τ := τ) j k
    Finset.univ B (fun _ => δOrd)
  refine (h ?_ ?_).trans_eq ?_
  · intro u _
    have htest := testedCoverMass_fullAllocation owner k hfull
      (packet9RemainderCutoffKernel D F τ (fun _ => True) ((L u).addressRemainderChange (R u) (j + 1)))
      A κ b s
    have heq : B u k = packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True) ((L u).addressRemainderChange (R u) (j + 1)))
      A κ b s := by
      simpa only [B, ite_eq_left ((hr k).mpr rfl), packet9InheritedSourcedChildActivity,
        ite_eq_left rfl, ite_true, s] using htest
    cases u <;> exact heq.le
  · intro u _ i hi
    rw [show B u i = E u i from ite_eq_right (mt (hr i).mp hi)]
    exact hE u i hi
  · simp

/-- A full-word unmarked child keeps its unmarked cap across the
switches. The ordinary selected child supplies the chronological gain. -/
theorem packet9_inheritedFullSiblingProduct_sum_le_of_incomingCaps
    {D : KernelChart} {m r : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 2) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 2) → Fin (r + 2)) (k d : Fin (r + 2)) (hdk : d ≠ k)
    (hfull : (item5AllocationSlots owner d).length = m + 2)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀) (hb : 0 ≤ b)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (T δOrd : ENNReal)
    (hT : ∀ p, packet9RouteBTailIncomingMass Q P A F κ b τ (j + 1) (some p) ≤ T) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Y t.val)
    let R (u : Option (Fin (j + 1))) := X.replaceBefore Y (u.elim 0 (fun t => t.val + 1))
    let E u i := inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
    (∀ u i, i ≠ k → i ≠ d → E u i ≤ δOrd) →
    (∑ u, ∏ i, if i ∈ Set.range owner then
      packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i) ≤
    T * δOrd ^ r *
      ENNReal.ofReal (B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j)) := by
  intro X Y s L R E hE
  let B u i := if i ∈ Set.range owner then
    packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i
  have hr := fullAllocation_range (by omega : 0 < m + 2) owner d hfull
  have hempty (u i) (hi : i ≠ d) : B u i = E u i := ite_eq_right (mt (hr i).mp hi)
  apply packet9_fullWordSiblingProduct_sum_le_of_commonPredecessors k d hdk hCommon
    P Q j F hδ hδε ha₀ hB₀ hP hQ hD B T δOrd
  · intro u
    exact (hempty u k (fun h => hdk h.symm)).le
  · intro u
    let H : Hist (j + 1) := fun a => (L u).history a.val
    let U := packet9SourcedCutoffInput (D := D) H ((L u).source (j + 1)) F τ (fun _ => True)
      (if d < k then (R u).addressRemainder (j + 1) else (L u).addressRemainder (j + 1))
    have heq : B u d = packet9TestedPositiveCoverMass U A κ b s := by
      simpa only [B, ite_eq_left ((hr d).mpr rfl), packet9InheritedSourcedChildActivity,
        ite_eq_right hdk, s, U, H] using testedCoverMass_fullAllocation owner d hfull U A κ b s
    refine heq.le.trans ((packet9_inheritedUnmarkedChild_le_incoming Q P A F j u k d
      (κ := κ) (κ' := κ) (τ := τ) (τ' := τ) le_rfl le_rfl hb).trans ?_)
    let p := if d < k then u.elim 0 (fun t => t.val + 1) + 1 else u.elim 0 (fun t => t.val + 1)
    cases u <;> by_cases hd : d < k <;> simpa only [p, hd, ite_true, ite_false,
      Option.elim_none, Option.elim_some] using hT p
  · intro u i hik hid
    exact (hempty u i hid).le.trans (hE u i hik hid)

end TiltedIsing.Impl.RG.Weak51
end
