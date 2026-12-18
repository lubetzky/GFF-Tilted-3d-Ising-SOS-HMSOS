-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSelectedCover
public import TiltedIsing.Impl.RG.RouteBTailPeriod

import all TiltedIsing.Impl.RG.RouteBSuccessorCarry
import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Positive-field input cap for the selected sourced birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected sourced child's normalized cover pays the current
difference price times the old unmarked cap. The prepared local
difference adds a term only on the singleton. -/
theorem packet9_freshSelectedCover_le_of_differenceBudget
    {D : KernelChart} {q : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ) (hj : j ≠ 0)
    (F : Item5Cutoff) (A : Fin (q + 1) → CoefficientRgEdge → ℂ)
    {κWide ρ c₁ cΓ M κ b τ a₀ N : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) j)
    (hA : ∀ i, Summable (fun e => ‖A i e‖) ∧ (∑' e, ‖A i e‖) ≤ N)
    (B : ENNReal)
    (hB : packet9RouteBTailIncomingMass Q P A F κ b τ j (some (j + 1)) ≤ B) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let a := a₀ * decay (1 / 32) ^ j
    packet9TestedPositiveCoverMass (packet9FreshSelectedCover X Y j F τ) A κ b s ≤
      (if q = 0 then ENNReal.ofReal ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a * N) else 0) +
        ENNReal.ofReal (18 * a) * B := by
  intro X Y s a
  let H (Z : Item5PrimitivePrefix D) : Hist j := fun i => Z.history i.val
  let Γ e v w := Y.source j e v w - X.source j e v w
  let ζ := 1 + KernelChart.z (H X)
  let ξ := 1 + KernelChart.z (H Y)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hRatio : ‖ξ - ζ‖ ≤ a := by
    change ‖(1 + (Y.history j).2) - (1 + (X.history j).2)‖ ≤ a
    change ‖(1 + (if j < j + 1 then Q.history j else P.history j).2) -
      (1 + (if j < j then Q.history j else P.history j).2)‖ ≤ a
    simp only [Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false, add_sub_add_left_eq_sub]
    rw [norm_sub_rev]
    refine (le_trans ?_ (hD.2.2.2 j le_rfl).2.1)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  rw [packet9_freshSelectedCover_testedPositiveCoverMass X Y j (q + 1) F τ A hb hs.le]
  refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))) ?_)
  · cases q with
    | zero =>
      simpa only [ite_true] using packet9_freshSourcedSingletonLocal_le_of_differenceBudget
        P Q j hj hκ hb hD A (hA 0).1 (hA 0).2
    | succ q =>
      have hzero (e : Fin (q + 2) → CoefficientRgEdge) :
          (Item5CenteredState.localState D).prepared (H X) Γ (List.ofFn e) = fun _ _ _ => 0 := by
        funext n l x
        let v : Item5RemainderSlot := ⟨List.ofFn e, n, l, x⟩
        exact localPrepared_zero_of_many_sources (H X) Γ v (by simp [v])
      change packet9TestedPositiveCoverMass ((Item5CenteredState.localState D).prepared (H X) Γ) A κ b s ≤ _
      unfold packet9TestedPositiveCoverMass
      simp only [hzero, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero,
        Nat.succ_ne_zero, ite_false, le_refl]
  · simpa only [packet9RouteBTailIncomingMass, Nat.min_self, X, s] using hB

end TiltedIsing.Impl.RG.Weak51
end
