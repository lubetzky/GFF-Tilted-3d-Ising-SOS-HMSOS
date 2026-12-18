-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffMap
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets
import Mathlib.Tactic

/-! # The inherited positive unary envelope on the chronological cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem Env.of_partialFibres {P I J : Type}
    {row : P → I → ENNReal} {out : P → J → ENNReal} {cap : ENNReal}
    (h : Env row cap) (map : I → Option J)
    (hle : ∀ u a, out u a ≤ ∑' v : {v // map v = some a}, row u v.val) :
    Env out cap := by
  have ho : Env (fun u (a : Option J) => a.elim 0 (out u)) cap := by
    refine h.fiber map ?_
    rintro u (_ | a)
    · exact zero_le
    · exact hle u a
  obtain ⟨B, hrow, hsum⟩ := ho
  refine ⟨B ∘ some, fun u a => hrow u (some a), ?_⟩
  exact (ENNReal.tsum_comp_le_tsum_of_injective (f := @some J)
    (fun _ _ h => Option.some.inj h) B).trans hsum

/-- The predecessor envelope controls the complete positive unary
occurrences on the same cutoff when the current primitives agree.
The inherited tag restriction and the segment weight use the same
weight on both sides. -/
theorem Item5PrimitivePrefix.sourceWickUnary_env_of_shellControl
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    {g : JetKernelOneStepPairingData D.p}
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hz : 1 + (X.history j).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    {cap : ENNReal} :
    let R := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow R (T.marked X Y j m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
      (T.wick X Y j true m) F w κ b s (infraredScale D.shell (j + 1)))
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        cap) := by
  intro R T s w h
  let H : Hist j := fun k => X.history k.val
  have S' : JetKernelTreeShellControl (X.paired j) κ s
      (‖1 + KernelChart.z H‖ * c₁) (‖1 + KernelChart.z H‖ * cΓ) := by
    rw [hp]
    exact rescalePairing_shellControl S (1 + (X.history j).2) ‖1 + (X.history j).2‖
      (norm_pos_iff.mpr hz) le_rfl
  have hforward := Item5PositiveUnaryColumnIndex.env_of_predecessor H (X.source j) S'
    hκ hb hz hreserve (T.marked X Y j m) F w h
  obtain ⟨map, hmap⟩ := X.exists_sourceWickUnary_fibre_bound_of_current Y j m hh hΓ
    (congrArg JetKernelOneStepPairingData.value hg) F w κ b
  exact (item5_positiveUnaryExterior_env hforward).of_partialFibres map hmap

/-- At every shell strictly after a chronological birth, the original
positive unary cutoff has a translation-uniform envelope inherited from
the marked predecessor. Choosing `keep` to require an ordinary endpoint
retains that tag's activity, including when the activity vanishes. -/
theorem Item5PrescribedExpansion.sourceWickUnary_env_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (F : Item5Cutoff) (τ : ℝ) (m : ℕ) (keep : List (Option ℕ) → Prop)
    (j : ℕ) (hj : 0 < j) (hJ : j ≤ J) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j) {cap : ENNReal} :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow (old.addressRemainderChange new j)
      (T.marked old new j m) F w κ b s s) cap →
    Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new j true)
      (T.wick old new j true m) F w κ b s (infraredScale D.shell (j + 1)))
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        cap) := by
  intro P Q old new T s w h
  obtain ⟨hh, hΓ, hg⟩ := P.inheritedCursors_current Q j birth hbirth
  have hOldHistory : old.history j = X.history j := by
    cases birth with
    | none => rfl
    | some k =>
      have hk := Nat.not_lt.mpr (hbirth k rfl).le
      simp only [old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false, P,
        Item5PrescribedExpansion.toPrimitive]
  have hOldPair : old.paired j = rescalePairing (X.oldPair j) (1 + (X.history j).2) := by
    cases birth with
    | none => rfl
    | some k =>
      have hk := Nat.not_lt.mpr (hbirth k rfl).le
      simp only [old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false, P,
        Item5PrescribedExpansion.toPrimitive]
  obtain ⟨_, hz, _, _, hShell⟩ := hX.2.2.2.2.2.2 j hJ
  have hBase : Nonempty (JetKernelTreeShellControl (X.oldPair j) κWide s c₁ cΓ) := by
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hj).elim
    | succ k =>
      cases hl : D.loc with
      | taylor => simpa only [KernelChart.item5ShellControl, hl] using hShell
      | sine =>
        obtain ⟨S⟩ : Nonempty (SineBranchShellControl (X.oldPair (k + 1)) κWide
            (infraredScale D.shell (k + 1)) c₁ cΓ M) := by
          simpa only [KernelChart.item5ShellControl, hl] using hShell
        have hWide : 0 ≤ κWide := hκ.trans hκWide
        have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
          Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
        exact ⟨S.shell.lowerRate hWide (le_mul_of_one_le_right hWide hRoot)⟩
  obtain ⟨S⟩ := hBase
  have hζ : (95 / 96 : ℝ) ≤ ‖1 + (X.history j).2‖ := by
    have htriangle := norm_sub_le (1 + (X.history j).2) (X.history j).2
    rw [add_sub_cancel_right, norm_one] at htriangle
    linarith [hz.trans hsmall]
  have hn : 1 + (old.history j).2 ≠ 0 := by
    rw [hOldHistory]
    exact norm_ne_zero_iff.mp (ne_of_gt ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ))
  have hreserve : 1 / Real.sqrt (2 * ‖1 + (old.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hOldHistory]
    exact jetKernelOneStep_history_self_reserve _ _ hζ hdegree
  have hp : old.paired j = rescalePairing (X.oldPair j) (1 + (old.history j).2) := by
    rw [hOldHistory, hOldPair]
  exact old.sourceWickUnary_env_of_shellControl new j m hκ hb F τ keep hh hΓ hg
    (S.lowerRate hκ hκWide) hp hn hreserve h

end TiltedIsing.Impl.RG.Packet3
