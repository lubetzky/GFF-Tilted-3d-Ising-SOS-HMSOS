-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSingleton
import TiltedIsing.Impl.RG.RouteBSuccessorCarry
import Mathlib.Tactic

/-! # The carry and the two successor channels -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The original positive-field Wick mass at one chronological switch. -/
@[expose] noncomputable def packet9RouteBChronologicalWickMass
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (κ b τ : ℝ) (n : ℕ) (u : Option (Fin (n + 1))) : ENNReal :=
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  let left : Option (Fin (n + 1)) → Item5PrimitivePrefix G
    | none => X
    | some t => X.replaceBefore Z t.val
  let right : Option (Fin (n + 1)) → Item5PrimitivePrefix G
    | none => X.replaceBefore Z 0
    | some t => X.replaceBefore Z (t.val + 1)
  let L := left u
  let R := right u
  packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
    (fun v => L.addressFieldMarks R n v (L.addressRemainder n)
      (R.addressRemainder n) (L.addressRemainderChange R n))) A κ b (infraredScale G.shell (n + 1))

/-- Outside the carry, a higher-order old channel consists of the
untouched Wick mass or the Wick mass at strictly inherited switches.
The singleton uses its full outgoing mass. -/
@[expose] noncomputable def packet9RouteBSuccessorOldMass
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (κ b τ : ℝ) (n : ℕ) (switch : Option ℕ) : ENNReal :=
  if q = 0 then packet9RouteBTailIncomingMass Y P A F κ b τ (n + 1) switch
  else
    match switch with
    | none => ∑ u ∈ Finset.univ.erase (some (Fin.last n)),
        packet9RouteBChronologicalWickMass Y P A F κ b τ n u
    | some p =>
      let Z := match p with
        | 0 => P.toPrimitive
        | t + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min t (n + 1))
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => Z.addressFieldRows n v (Z.addressRemainder n))) A κ b (infraredScale G.shell (n + 1))

/-- The fresh marked channel is charged the new divisor and the Wick
rows born at the current shell. -/
@[expose] noncomputable def packet9RouteBSuccessorFreshMass
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (κ b τ : ℝ) (n : ℕ) (switch : Option ℕ) : ENNReal :=
  if q = 0 ∨ switch.isSome then 0
  else
    let ζ (Z : Item5PrimitivePrefix G) := 1 + (Z.history n).2
    ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ Y.toPrimitive - ζ P.toPrimitive‖) *
      packet9RouteBTailIncomingMass Y P A F κ b τ n (some (n + 1)) +
      packet9RouteBChronologicalWickMass Y P A F κ b τ n (some (Fin.last n))

private theorem markedSuccessor_le_carry_add_chronologicalWick
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (hq : q ≠ 0) (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (j : ℕ) {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let H (V : Item5PrimitivePrefix G) := (V.history (j + 1)).2
    let g := 1 - (2 : ℝ) ^ (-(2 * ell))
    (∀ V ∈ ({X, Z} : Set (Item5PrimitivePrefix G)), ‖H V‖ ≤ g) →
    (∀ V ∈ ({X, Z} : Set (Item5PrimitivePrefix G)),
      1 + H V ≠ 0 ∧ ‖(1 + H V)⁻¹‖ ≤ 4 / 3) →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) none ≤
      ENNReal.ofReal (decay (3 / 4)) * packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none +
        (ENNReal.ofReal ((4 / 3 : ℝ) * ‖(1 + H Z) - (1 + H X)‖) *
          packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some (j + 2)) +
          ∑ u, packet9RouteBChronologicalWickMass Y P A F κ b τ (j + 1) u) := by
  intro X Z H g hHist hDiv
  have hH (p : ℕ) : ‖H (X.replaceBefore Z p)‖ ≤ g := by
    unfold H
    simp only [Item5PrimitivePrefix.replaceBefore]
    split
    · exact hHist Z (by simp)
    · exact hHist X (by simp)
  let left : Option (Fin (j + 2)) → Item5PrimitivePrefix G
    | none => X
    | some t => X.replaceBefore Z t.val
  let right : Option (Fin (j + 2)) → Item5PrimitivePrefix G
    | none => X.replaceBefore Z 0
    | some t => X.replaceBefore Z (t.val + 1)
  let f (u : Option (Fin (j + 2))) :=
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (fun v => (left u).addressFieldMarks (right u) (j + 1) v ((left u).addressRemainder (j + 1))
        ((right u).addressRemainder (j + 1)) ((left u).addressRemainderChange (right u) (j + 1))))
      A κ b (infraredScale G.shell (j + 2))
  have hf (u : Option (Fin (j + 2))) :
      packet9RouteBChronologicalWickMass Y P A F κ b τ (j + 1) u = f u := by
    cases u <;> rfl
  simp only [hf, decay]
  exact packet9_markedSuccessorMass_le_carry_ratio_wick Y P hq hY hP A F j (τ := τ)
    hκ hb hell hell' hDiv (fun u => match u with
      | none => hH 0
      | some t => hH (t.val + 1))

/-- Split the tested successor into its normalized carry and the two
old and fresh masses used by the recurrence. -/
theorem packet9RouteB_successor_le_carry_old_fresh
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (j : ℕ) {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let H (V : Item5PrimitivePrefix G) := (V.history (j + 1)).2
    let g := 1 - (2 : ℝ) ^ (-(2 * ell))
    (∀ V ∈ ({X, Z} : Set (Item5PrimitivePrefix G)), ‖H V‖ ≤ g) →
    (∀ V ∈ ({X, Z} : Set (Item5PrimitivePrefix G)),
      1 + H V ≠ 0 ∧ ‖(1 + H V)⁻¹‖ ≤ 4 / 3) →
    ∀ t, packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) t ≤
      ENNReal.ofReal (decay (3 / 4)) * packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) t +
        (packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) t +
          packet9RouteBSuccessorFreshMass Y P A F κ b τ (j + 1) t) := by
  intro X Z H g hHist hDiv t
  by_cases hq : q = 0
  · unfold packet9RouteBSuccessorOldMass packet9RouteBSuccessorFreshMass
    rw [ite_eq_left hq, ite_eq_left (Or.inl hq), add_zero]
    exact le_add_of_nonneg_left bot_le
  have hH (p : ℕ) : ‖H (X.replaceBefore Z p)‖ ≤ g := by
    unfold H
    simp only [Item5PrimitivePrefix.replaceBefore]
    split
    · exact hHist Z (by simp)
    · exact hHist X (by simp)
  cases t with
  | some p =>
    let V := match p with
      | 0 => X
      | t + 1 => X.replaceBefore Z (min t (j + 2))
    have hV : ‖H V‖ ≤ g := by
      cases p with
      | zero => exact hHist X (by simp)
      | succ t => exact hH (min t (j + 2))
    have h := packet9_unmarkedSuccessorMass_le_carry_add_other Y P hY hP A F j p (τ := τ) hκ hb hell hell' hV
    have hW := packet9_testedUnmarkedOther_eq_wick V V (j + 1) hq F τ A κ b
    unfold packet9RouteBSuccessorOldMass packet9RouteBSuccessorFreshMass
    have hsome : q = 0 ∨ (some p : Option ℕ).isSome := Or.inr rfl
    rw [ite_eq_right hq, ite_eq_left hsome, add_zero]
    exact h.trans (add_le_add_right hW.le _)
  | none =>
    have h := markedSuccessor_le_carry_add_chronologicalWick Y P hq hY hP A F j
      (τ := τ) hκ hb hell hell' hHist hDiv
    let n := j + 1
    let last : Option (Fin (n + 1)) := some (Fin.last n)
    let W := packet9RouteBChronologicalWickMass Y P A F κ b τ n
    let D := ENNReal.ofReal ((4 / 3 : ℝ) * ‖(1 + H Z) - (1 + H X)‖) *
      packet9RouteBTailIncomingMass Y P A F κ b τ n (some (n + 1))
    unfold packet9RouteBSuccessorOldMass packet9RouteBSuccessorFreshMass
    rw [ite_eq_right hq, ite_eq_right (by simpa only [Option.isSome_none, Bool.false_eq_true, or_false] using hq)]
    change _ ≤ _ + ((∑ u ∈ Finset.univ.erase last, W u) + (D + W last))
    refine h.trans (add_le_add_right (le_of_eq ?_) _)
    change D + (∑ u, W u) = (∑ u ∈ Finset.univ.erase last, W u) + (D + W last)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
    ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
