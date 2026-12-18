-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildStep
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshUnaryChannel

import TiltedIsing.Impl.RG.RouteBRecurrenceFreshBranchCover

import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Fresh child and divisor contributions to the marked step -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Add the direct divisor and the selected unary child to the
child-marked branch at the last chronological switch. The remaining
terms are the original covariance-marked unary and branch rows. -/
theorem packet9_freshSuccessorMass_le_childBound_add_covarianceRows
    {D : KernelChart} {m : ℕ} (Q P : Item5PrescribedExpansion D) (hm : m ≠ 0)
    (hQ : SourceLaw Q.toPrimitive.initial) (J l : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ c₁ cΓ M κ τ b θ a₀ U : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ha₀ : 0 ≤ a₀)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (J + l))
    {c₁' cΓ' : ℝ} (hΓ : 0 ≤ cΓ') (B : ENNReal) :
    let j := J + l
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let ζ := 1 + (X.history j).2
    let ξ := 1 + (Y.history j).2
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := packet9RouteBSubwordWeight D.shell θ J m (some 0) * decay (1 / 4) ^ l
    let v := packet9RouteBSubwordWeight D.shell θ J m none * decay (1 / 4) ^ l
    let K := jetKernelOneStepSelfConstant * cΓ' / (b / (17 / 16)) ^ 2
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let R (unary : Bool) := item5RelativeOccurrenceRow (X.sourceWickAddresses Y j unary)
      (D.item5PositiveAddressTransport.wick X Y j unary m) F W κ b s t
    let cov (unary : Bool) := ∑' (u : Pt)
        (a : Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j unary (p.atAnchor 0)).Ix),
      if X.sourceWickMarkKind Y j unary (a.1.atAnchor 0) a.2 = .child then 0
        else R unary u a * packet9RelativeSourceTest A u a.1
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ' / b) ≤ 4 / 5 →
    JetKernelTreeShellControl (X.paired j) κ s c₁' (‖ζ‖ * cΓ') →
    packet9RouteBTailIncomingMass Q P A F κ b τ j (some (j + 1)) ≤ ENNReal.ofReal (w * U) →
    O * (∑' (p : InheritedGroupedColumn X Y j m pivot) (u : Pt),
      packet9InheritedColumnMassAt X Y j pivot A (R false) p u) ≤ B →
    packet9RouteBSuccessorFreshMass Q P A F κ b τ j none ≤
      (ENNReal.ofReal ((4 / 3 : ℝ) * a₀ * U * v) +
        ENNReal.ofReal ((18 * a₀ * K) * U * v) + B) +
      O * (cov true + cov false) := by
  intro j X Y ζ ξ s t w v K O W R cov hlo hξlo hmax hreserve hshell hIn hChild
  let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hwg : g * w = v := by
    unfold g w v packet9RouteBSubwordWeight
    simp only [Option.isNone_none, Option.isNone_some, ite_true, ite_false, Bool.false_eq_true, mul_one]
    ring
  have hg : 0 ≤ g := by unfold g; positivity
  have hw : 0 ≤ w := by
    have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hsJ.le _) (pow_nonneg (decay_pos _).le _)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg jetKernelOneStepSelfConstant_nonneg hΓ) (by positivity)
  have htime : decay (1 / 32) ^ j ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_add_right J l
    linarith only [hj]
  have hRatio : ‖(Y.history j).2 - (X.history j).2‖ ≤ a₀ * g := by
    change ‖(if j < j + 1 then Q.history j else P.history j).2 -
      (if j < j then Q.history j else P.history j).2‖ ≤ a₀ * g
    simp only [Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]
    rw [norm_sub_rev]
    refine (le_trans ?_ (hD.2.2.2 j le_rfl).2.1).trans (mul_le_mul_of_nonneg_left htime ha₀)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hRem : packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)) A κ b s ≤
        ENNReal.ofReal (w * U) := by
    simpa only [packet9RouteBTailIncomingMass, Nat.min_self, X, s] using hIn
  have hUnary : ENNReal.ofReal (18 * ‖(Y.history j).2 - (X.history j).2‖ * K) *
      packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)) A κ b s ≤
      ENNReal.ofReal ((18 * a₀ * K) * U * v) := by
    by_cases hU : 0 ≤ U
    · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by norm_num)) hK)) hRem).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← hwg]
      congr 1
      ring
    · have hz : ENNReal.ofReal (w * U) = 0 := ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hw (le_of_not_ge hU))
      rw [le_antisymm (hRem.trans_eq hz) zero_le, mul_zero]
      exact zero_le
  have hbranch := packet9_testedFreshBranchCover_le_childColumns_add_covarianceRows
    X Y j A pivot F (τ := τ) hκ hb.le
  have hbranch' : packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True) (X.sourceWickAddresses Y j false)) A κ b t ≤
      B + O * cov false := by
    refine hbranch.trans ?_
    change O * (_ + cov false) ≤ _
    rw [mul_add]
    exact add_le_add hChild le_rfl
  have hwick := packet9_freshChronologicalWickMass_le_unaryChild_add_remaining Q P j hQ A F
    (τ := τ) hκ hb hlo hξlo hmax hreserve hshell
  have hdirect := packet9_freshSuccessorMass_le_divisorBudget_add_wick Q P hm A F J l ha₀ hD hIn
  have hWickBound : packet9RouteBChronologicalWickMass Q P A F κ b τ j (some (Fin.last j)) ≤
      ENNReal.ofReal ((18 * a₀ * K) * U * v) + O * cov true + (B + O * cov false) :=
    hwick.trans (add_le_add (add_le_add hUnary le_rfl) hbranch')
  exact (hdirect.trans (add_le_add le_rfl hWickBound)).trans_eq (by rw [mul_add]; dsimp only [v]; ac_rfl)

end TiltedIsing.Impl.RG.Weak51
end
