-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshOrdinaryChild

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
import Mathlib.Tactic

/-! # Common predecessor bounds for ordinary children at the fresh switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The empty selected child pays one chronological gain, and an empty
sibling pays one ordinary small-activity factor. Both retain the finiteness
conditions of their original cutoff requests. -/
theorem packet9_freshOrdinaryInputs_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k i : Fin r)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let Z := if i < k then Y else X
    let H (V : Item5PrimitivePrefix D) : Hist J := fun u => V.history u.val
    let s := infraredScale D.shell J
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    let B := ENNReal.ofReal ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ)
    let B' := ENNReal.ofReal
      (((Item5CenteredState.selection D J []).card : ℝ) * ((C + 18 * (B₀ * δ)) * (a₀ * decay (1 / 32) ^ J)))
    if i = k then
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤ ∧
      (∑ c ∈ Item5CenteredState.selection D J [],
        ∑' n, ∑ l, emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M * s) (fun _ => True) c n l) ≤ B'
    else
      Item5OrdinaryRow.mass (Z.inheritedOrdinaryRegularRows Z J F τ (fun _ => True) k i) κ b s s < ⊤ ∧
      (∑ c ∈ Item5CenteredState.selection D J [],
        ∑' n, ∑ l, emptyChildLabelMass Z Z j F κ τ b (M * s) (fun _ => True) k i c n l) ≤ B := by
  intro J X Y Z H s C B B'
  by_cases hi : i = k
  · rw [ite_eq_left hi]
    have noTags (V : Item5PrescribedExpansion D) :
        V.OrdinaryEndpointBudget κWide (2 * b) J ∅ 1 := by
      simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
    have h := hCommon P Q J F ∅ hδ hδε zero_le_one le_rfl hP hQ hD
      (noTags P) (noTags Q) (some J) J le_rfl le_rfl false
    have hA : Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s ≤
        ENNReal.ofReal (B₀ * δ) := by
      unfold emptyBirthPredecessorRows
      simpa only [Bool.false_eq_true, false_implies, ite_false, s] using (h.2.2.1 X (.inl rfl)).1
    refine ⟨hA.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    let a := (C + 18 * (B₀ * δ)) * (a₀ * decay (1 / 32) ^ J)
    have ha : 0 ≤ a := by unfold a C; positivity [decay_pos (1 / 32 : ℝ)]
    calc
      _ ≤ ∑ _c ∈ Item5CenteredState.selection D J [], ENNReal.ofReal a := by
        exact Finset.sum_le_sum fun c _ =>
          packet9_freshEmptySelectedLabelMass_le_of_commonPredecessors hCommon P Q j F
            hδ hδε (zero_lt_one.trans_le hb) hM ha₀ hB₀ hP hQ hD c
      _ = B' := by
        simp only [B', Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        rfl
  · rw [ite_eq_right hi]
    have hdiag : inheritedEmptyChildBudget Z Z j F κ τ b (M * s) (fun _ => True) k i ≤ B := by
      have hX := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
        P Q j (J + 1) F hδ hδε hb hM hB₀ hP hQ hD
      have hY := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
        P Q j (J + 1 + 1) F hδ hδε hb hM hB₀ hP hQ hD
      unfold Z
      split
      · simpa only [Nat.min_self, Y, J, s, B] using hY
      · simpa only [min_eq_left (Nat.le_succ J), X, J, s, B] using hX
    exact ⟨(packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget Z Z j F κ τ b M k i
      (hdiag.trans_lt ENNReal.ofReal_lt_top)).1,
      packet9_freshEmptySiblingLabelMass_le_of_commonPredecessors k i hi hCommon
        P Q j F hδ hδε hb hM hB₀ hP hQ hD⟩

end TiltedIsing.Impl.RG.Weak51
end
