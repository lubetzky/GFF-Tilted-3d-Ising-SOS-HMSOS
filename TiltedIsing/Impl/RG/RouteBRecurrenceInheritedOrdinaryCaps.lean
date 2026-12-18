-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import Mathlib.Tactic

/-! # Uniform ordinary sibling activity in the inherited branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- An ordinary unmarked sibling uses the common ordinary predecessor
cap and the local history activity at the same shell. -/
theorem packet9_inheritedOrdinarySibling_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k i : Fin r) (hi : i ≠ k)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (u : Option (Fin (j + 1))) {δ a₀ : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let X := P.toPrimitive
    let Z := Q.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    inheritedEmptyChildBudget L R j F κ τ b (M * infraredScale D.shell (j + 1))
      (fun _ => True) k i ≤ ENNReal.ofReal ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) := by
  intro X Z L R
  let birth := u.map Fin.val
  have hb' : ∀ t, birth = some t → t < j + 1 := by
    intro t ht
    cases u with
    | none => simp [birth] at ht
    | some v => exact (Option.some.inj ht) ▸ v.isLt
  have hbirth : birth.getD 0 ≤ j + 1 := by
    cases u with
    | none => exact Nat.zero_le _
    | some v => exact v.isLt.le
  have noTags (V : Item5PrescribedExpansion D) :
      V.OrdinaryEndpointBudget κWide (2 * b) (j + 1) ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have h := hCommon P Q (j + 1) F ∅ hδ hδε zero_le_one le_rfl hP hQ hD
    (noTags P) (noTags Q) birth (j + 1) hbirth le_rfl false
  have hhist : L.history (j + 1) = R.history (j + 1) := by
    have hc := X.inheritedCursors_current Z (j + 1) birth hb'
    cases u <;> exact hc.1
  have hleft : L.history (j + 1) = P.history (j + 1) := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have ht := hP.2.2.2.2.2.2 (j + 1) le_rfl
  have hmax : max ‖(L.history (j + 1)).1‖ ‖(L.history (j + 1)).2‖ ≤ δ := by
    rw [hleft]
    exact max_le ht.1 (ht.2.1.trans h.2.2.2.2.2.1)
  have hζ : ‖1 + (L.history (j + 1)).2‖ ≤ 2 := by
    have hz := (le_max_right _ _).trans (hmax.trans h.2.2.2.1)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [hz]
  have hreg :
      Item5OrdinaryRow.mass (L.inheritedOrdinaryRegularRows R (j + 1) F τ (fun _ => True) k i)
        κ b (infraredScale D.shell (j + 1)) (infraredScale D.shell (j + 1)) ≤ ENNReal.ofReal (B₀ * δ) := by
    let T := if i < k then R else L
    have hT : T = L ∨ T = R := by unfold T; split <;> simp
    have hT' : T = (birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)) ∨
        T = P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ) := by
      cases u <;> exact hT
    have hcap := (h.2.2.1 T hT').1
    unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
    rw [ite_eq_right hi]
    simpa only [Bool.false_eq_true, false_implies, ite_false, T] using hcap
  refine (inheritedEmptyChildBudget_le_of_history L R j F κ τ b M hb hM hhist
    (fun _ => True) k i δ hζ (hmax.trans h.2.2.2.1) (fun _ => hmax) _ hreg).trans_eq ?_
  rw [ite_eq_left (show i ≠ k ∧ True from ⟨hi, trivial⟩)]
  have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
  rw [← ENNReal.ofReal_add (mul_nonneg hB₀ hδ) (mul_nonneg hC hδ), add_mul]

/-- A finite empty-child budget supplies both ordinary finiteness
guards required by the inherited component count. -/
theorem packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget
    {D : KernelChart} {r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b M : ℝ) (k i : Fin r) :
    let s := infraredScale D.shell (j + 1)
    inheritedEmptyChildBudget X Y j F κ τ b (M * s) (fun _ => True) k i < ⊤ →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (fun _ => True) k i)
      κ b s s < ⊤ ∧
    (D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y (j + 1) F τ (fun _ => True) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) := by
  intro s h
  constructor
  · exact (self_le_add_right _ _).trans_lt h
  · intro hloc
    rw [X.inheritedTaylorChild_mass Y (j + 1) F κ b τ (fun _ => True) k i]
    simpa [inheritedEmptyChildBudget, hloc, s] using h

end TiltedIsing.Impl.RG.Weak51
end
