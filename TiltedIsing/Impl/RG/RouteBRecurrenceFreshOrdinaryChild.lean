-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBudget
public import TiltedIsing.Impl.Reference.Geometric

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyLabelBudget
import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import Mathlib.Tactic

/-! # Ordinary selected child at a fresh switch -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal
open Classical

namespace TiltedIsing.Impl.RG.Weak51

open Item5BranchPlacementLabel

/-- The selected source-free child pays for both the local change and the
divisor acting on the old ordinary remainder, with the common cutoff reserve. -/
theorem packet9_freshEmptySelectedLabelMass_le_of_commonPredecessors
    {D : KernelChart}
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 0 < b) (hM : 0 ≤ M)
    (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (kind : Item5InputComponent) :
    let t := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive t
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let s := infraredScale D.shell t
    let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
    (∑' n, ∑ l, emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (fun _ => True) kind n l) ≤
      ENNReal.ofReal ((C + 18 * (B₀ * δ)) * (a₀ * decay (1 / 32) ^ t)) := by
  intro t X Y H K s C
  let a := a₀ * decay (1 / 32) ^ t
  let A := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ (fun _ => True)) κ b s s
  have noTags (V : Item5PrescribedExpansion D) :
      V.OrdinaryEndpointBudget κWide (2 * b) t ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have h := hCommon P Q t F ∅ hδ hδε zero_le_one le_rfl hP hQ hD
    (noTags P) (noTags Q) (some t) t le_rfl le_rfl false
  have hA : A ≤ ENNReal.ofReal (B₀ * δ) := by
    unfold A emptyBirthPredecessorRows
    simpa only [Bool.false_eq_true, false_implies, ite_false, s]
      using (h.2.2.1 X (.inl rfl)).1
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcount := P.emptyBirthSelectedLabelMass_sum_le_of_admissible Q j t le_rfl F κ τ b (M * s)
    hb (mul_nonneg hM hs.le) hM h.2.2.2.1 h.2.2.2.2.1 hP hQ hD
    (fun _ => True) kind le_rfl (hA.trans_lt ENNReal.ofReal_lt_top)
  have ha : 0 ≤ a := mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  have hC : 0 ≤ C := by unfold C; positivity
  have hle : ENNReal.ofReal (C * a) + ENNReal.ofReal (18 * a) * ENNReal.ofReal (B₀ * δ) =
      ENNReal.ofReal ((C + 18 * (B₀ * δ)) * a) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simp only [ite_eq_left (show True from trivial)] at hcount
  refine hcount.trans ((add_le_add le_rfl ?_).trans_eq hle)
  split
  · exact mul_le_mul' le_rfl hA
  · positivity

/-- An empty sibling at the fresh switch uses the unmarked label array of
its chronological side. Summing over the selected ordinary components keeps
the common predecessor bound. -/
theorem packet9_freshEmptySiblingLabelMass_le_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k i : Fin r) (hi : i ≠ k)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    {δ a₀ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let t := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive t
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
    let Z := if i < k then Y else X
    let s := infraredScale D.shell t
    (∑ c ∈ Item5CenteredState.selection D t [],
      ∑' n, ∑ l, emptyChildLabelMass Z Z j F κ τ b (M * s) (fun _ => True) k i c n l) ≤
      ENNReal.ofReal ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) := by
  intro t X Y Z s
  let cap := ENNReal.ofReal ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ)
  have hdiag : inheritedEmptyChildBudget Z Z j F κ τ b (M * s) (fun _ => True) k i ≤ cap := by
    have hX := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
      P Q j (t + 1) F hδ hδε hb hM hB₀ hP hQ hD
    have hY := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
      P Q j (t + 1 + 1) F hδ hδε hb hM hB₀ hP hQ hD
    unfold Z
    split
    · simpa only [Nat.min_self, Y, t, s, cap] using hY
    · simpa only [min_eq_left (Nat.le_succ t), X, t, s, cap] using hX
  obtain ⟨hG, hT⟩ := packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget Z Z j F κ τ b M k i
    (hdiag.trans_lt ENNReal.ofReal_lt_top)
  rw [emptyChildLabelMass_sum_components Z Z j F κ τ b (M * s) (zero_lt_one.trans_le hb)
    (fun _ => True) k i hG hT]
  exact hdiag

end TiltedIsing.Impl.RG.Weak51
end
