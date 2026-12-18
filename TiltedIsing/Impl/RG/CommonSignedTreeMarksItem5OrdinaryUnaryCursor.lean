-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets
import Mathlib.Tactic

/-! # Inherited unary bounds on the actual two chronological cursors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- A positive shell strictly after the birth uses the same primitive
pairing and incoming ratio at both cursors. Thus its inherited unary
mass is bounded from the old-unit admissibility budget and the preceding
allocated mass, for any ordinary endpoint restriction. -/
theorem ordinaryWickMarkMass_unary_le_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (j : ℕ) (hj : 0 < j) (hJ : j ≤ J) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (old.addressRemainderChange new j r.slot).cutoffMass F w
    old.ordinaryWickMarkMass new F j true κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass A κ b s s := by
  intro P Q old new s w A
  have hcursor : birth.elim 0 Nat.succ ≤ j := by
    cases birth with
    | none => exact Nat.zero_le _
    | some k => exact Nat.succ_le_of_lt (hbirth k rfl)
  have hcur : ¬ j < birth.elim 0 Nat.succ := Nat.not_lt.mpr hcursor
  have hOldHistory : old.history j = X.history j := by
    cases birth with
    | none => rfl
    | some k =>
      have hk := Nat.not_lt.mpr (hbirth k rfl).le
      simp only [old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false, P, toPrimitive]
  have hNewHistory : new.history j = X.history j := by
    simp only [new, Item5PrimitivePrefix.replaceBefore, hcur, ite_false, P, toPrimitive]
  have hOldPair : old.paired j = rescalePairing (X.oldPair j) (1 + (X.history j).2) := by
    cases birth with
    | none => rfl
    | some k =>
      have hk := Nat.not_lt.mpr (hbirth k rfl).le
      simp only [old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false, P, toPrimitive]
  have hNewPair : new.paired j = rescalePairing (X.oldPair j) (1 + (X.history j).2) := by
    simp only [new, Item5PrimitivePrefix.replaceBefore, hcur, ite_false, P, toPrimitive]
  obtain ⟨_, hz, _, _, hShell⟩ := hX.2.2.2.2.2.2 j hJ
  have hBase : Nonempty (JetKernelTreeShellControl (X.oldPair j) κWide s c₁ cΓ) := by
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hj).elim
    | succ j =>
      cases hl : D.loc with
      | taylor => simpa only [KernelChart.item5ShellControl, hl] using hShell
      | sine =>
        obtain ⟨S⟩ : Nonempty (SineBranchShellControl (X.oldPair (j + 1)) κWide
            (infraredScale D.shell (j + 1)) c₁ cΓ M) := by
          simpa only [KernelChart.item5ShellControl, hl] using hShell
        have hWide : 0 ≤ κWide := hκ.trans hκWide
        have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
          Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
        exact ⟨S.shell.lowerRate hWide (le_mul_of_one_le_right hWide hRoot)⟩
  obtain ⟨S⟩ := hBase
  have hζ : (95 / 96 : ℝ) ≤ ‖1 + (X.history j).2‖ := by
    have h := norm_sub_le (1 + (X.history j).2) (X.history j).2
    rw [add_sub_cancel_right, norm_one] at h
    linarith [hz.trans hsmall]
  have hn : (1 + (old.history j).2) ≠ 0 := by
    rw [hOldHistory]
    exact norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ))
  have hreserve : 1 / Real.sqrt (2 * ‖1 + (old.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hOldHistory]
    exact jetKernelOneStep_history_self_reserve _ _ hζ hdegree
  have hp : old.paired j = rescalePairing (X.oldPair j) (1 + (old.history j).2) := by
    rw [hOldHistory, hOldPair]
  exact old.ordinaryWickMarkMass_unary_le_of_shellControl new F j hκ hb τ keep
    (hOldHistory.trans hNewHistory.symm) (hOldPair.trans hNewPair.symm)
    (X.oldPair j) (S.lowerRate hκ hκWide) hp hn hreserve

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
