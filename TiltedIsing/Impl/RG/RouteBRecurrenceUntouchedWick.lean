-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUnary

import all TiltedIsing.Impl.RG.RouteBSuccessorCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressPrefix

/-! # The unary and branching selections of the untouched tested successor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The untouched arity partition keeps the cutoff and each original
source test at the successor scale. -/
theorem packet9_testedUntouchedWick_eq_unary_add_branch
    {D : KernelChart} {m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (κ b τ : ℝ) :
    let t := infraredScale D.shell (j + 1)
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    packet9TestedPositiveCoverMass (K (fun v => X.addressFieldRows j v (X.addressRemainder j))) A κ b t =
      packet9TestedPositiveCoverMass (K (X.unchangedWickAddresses j true)) A κ b t +
        packet9TestedPositiveCoverMass (K (X.unchangedWickAddresses j false)) A κ b t := by
  intro t K
  apply testedCoverMass_eq_add
  intro q e l x
  simp only [Item5PrimitivePrefix.addressFieldRows, Item5PrimitivePrefix.unchangedWickAddresses,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => decide (i.1.siblings = 0) = true)]
  simp only [Bool.not_eq_true]

/-- Outside the carry, the higher-order unmarked successor charges
the unary coefficient at its own incoming prefix and retains the
original tested branch on that same prefix. -/
theorem packet9_unmarkedSuccessorOldMass_le_unary_add_branch
    {D : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion D) (hm : m ≠ 0)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j p : ℕ)
    {κ b τ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {g : JetKernelOneStepPairingData D.p}
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ) :
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 1))
    SourceLaw X.initial →
    X.paired j = rescalePairing g (1 + (X.history j).2) →
    1 + (X.history j).2 ≠ 0 →
    1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 →
    packet9RouteBSuccessorOldMass Y P A F κ b τ j (some p) ≤
      ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        packet9RouteBTailIncomingMass Y P A F κ b τ j (some p) +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
        (X.unchangedWickAddresses j false)) A κ b (infraredScale D.shell (j + 1)) := by
  intro X hX hp hζ hreserve
  have hu := packet9_testedUntouchedUnary_le X j hX F τ A hκ hb S hp hζ hreserve
  have he := packet9_testedUntouchedWick_eq_unary_add_branch X j F A κ b τ
  let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
  have ho : packet9RouteBSuccessorOldMass Y P A F κ b τ j (some p) =
      packet9TestedPositiveCoverMass (K (fun v => X.addressFieldRows j v (X.addressRemainder j)))
        A κ b (infraredScale D.shell (j + 1)) := by
    cases p <;> simp only [X, K, packet9RouteBSuccessorOldMass, ite_eq_right hm]
  have hi : packet9RouteBTailIncomingMass Y P A F κ b τ j (some p) =
      packet9TestedPositiveCoverMass (K (X.addressRemainder j)) A κ b (infraredScale D.shell j) := by
    cases p with
    | zero => rfl
    | succ n =>
      have heq :
          (P.toPrimitive.replaceBefore Y.toPrimitive (min n j)).addressRemainder j =
          (P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 1))).addressRemainder j := by
        by_cases hn : n ≤ j
        · rw [min_eq_left hn, min_eq_left (by omega : n ≤ j + 1)]
        · exact incomingRemainder_eq_of_visited P.toPrimitive Y.toPrimitive j _ _ (by omega) (by omega)
      exact congrArg (fun U => packet9TestedPositiveCoverMass (K U) A κ b (infraredScale D.shell j)) heq
  rw [ho, hi]
  exact he.le.trans (add_le_add hu le_rfl)

end TiltedIsing.Impl.RG.Weak51
end
