-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedChild
public import TiltedIsing.Impl.Reference.Geometric

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingSlices
import TiltedIsing.Impl.RG.RouteBTail
import Mathlib.Tactic

/-! # Tested local source price at the fresh switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The prepared singleton at the fresh switch pays for the actual local
source change against its ordered profile. The difference budget supplies
the same chronological gain used for the ratio change. -/
theorem packet9_freshSourcedSingletonLocal_le_of_differenceBudget
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ) (hj : j ≠ 0)
    {κWide ρ c₁ cΓ M κ b a₀ L : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) j)
    (A : Fin 1 → CoefficientRgEdge → ℂ)
    (hA : Summable (fun e => ‖A 0 e‖)) (hL : (∑' e, ‖A 0 e‖) ≤ L) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let H : Hist j := fun i => X.history i.val
    let U := (Item5CenteredState.localState D).prepared H
      (fun e v w => Y.source j e v w - X.source j e v w)
    let s := infraredScale D.shell j
    packet9TestedPositiveCoverMass U A κ b s ≤
      ENNReal.ofReal ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s *
        (a₀ * decay (1 / 32) ^ j) * L) := by
  intro X Y H U s
  let Γ e v w := Y.source j e v w - X.source j e v w
  let V : SourceWord → Raw := fun e => match e with
    | [f] => sourceLocal f (Γ f)
    | _ => fun _ _ _ => 0
  have hΓ e v w : ‖Γ e v w‖ ≤ a₀ * decay (1 / 32) ^ j := by
    change ‖(if j < j + 1 then Q.source j else P.source j) e v w -
        (if j < j then Q.source j else P.source j) e v w‖ ≤ _
    rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _), norm_sub_rev]
    simpa using (hD.2.2.2 j le_rfl).2.2.1 e v w
  have hEq (e : Fin 1 → CoefficientRgEdge) : U (List.ofFn e) = V (List.ofFn e) := by
    funext n l x
    simp [U, V, Γ, List.ofFn_succ, hj, Item5CenteredState.prepared, Item5CenteredState.localState,
      KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize]
  have hmass : packet9TestedPositiveCoverMass U A κ b s = packet9TestedPositiveCoverMass V A κ b s := by
    unfold packet9TestedPositiveCoverMass
    simp only [hEq]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [hmass]
  exact (packet9TestedPositiveCoverMass_le V A hκ hb hs.le).trans
    (packet9TestedPositiveFieldMass_sourceLocal_le Γ A hs (hD.2.2.2 j le_rfl).1 hΓ hA hL)

/-- Separate the selected sourced child's ordinary inverse divisor and
single degree allowance from the local and predecessor label prices. -/
theorem packet9_freshSourcedLabelMass_le_normalized
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m n : ℕ) (F : Item5Cutoff) (τ : ℝ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (l : Fin n → JetLeg)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun i => Z.history i.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let L := (Item5CenteredState.localState D).prepared (H X)
      (fun e v w => Y.source j e v w - X.source j e v w)
    let R := packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    packet9TestedCoverLabelMass (packet9SourcedBirthCutoffInput X Y j F τ (fun _ => True))
      A κ b s l ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * ENNReal.ofReal ((17 / 16 : ℝ) ^ n) *
        (packet9TestedCoverLabelMass L A κ b s l +
          ENNReal.ofReal (18 * ‖ξ - ζ‖) * packet9TestedCoverLabelMass R A κ b s l) := by
  intro H ζ ξ L R hζ hξ hmax
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  let a := ENNReal.ofReal ((17 / 16 : ℝ) ^ n)
  let w := ‖ζ⁻¹ ^ (n / 2)‖ₑ * a
  have hw : 1 ≤ w := by
    have h := Item5BranchPlacementLabel.item5_birthSiblingNormalizer_enorm_le
      (ξ := (1 : ℂ)) (by norm_num) hζ₀ hmax n
    simpa [w, a] using h
  have hlocal : packet9TestedCoverLabelMass L A κ b s l ≤
      w * packet9TestedCoverLabelMass L A κ b s l := by
    simpa only [one_mul] using mul_le_mul' hw
      (le_rfl : packet9TestedCoverLabelMass L A κ b s l ≤ packet9TestedCoverLabelMass L A κ b s l)
  have h := packet9_sourcedBirth_testedLabelMass_le_of_ratioBounds X Y j m n F τ (fun _ => True)
    A l (κ := κ) hb hs hζ hξ hmax
  simp only [ite_eq_left (show True from trivial)] at h
  refine h.trans ?_
  rw [mul_add]
  refine add_le_add hlocal (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * ‖ξ - ζ‖)]
  change (ENNReal.ofReal (18 * ‖ξ - ζ‖) * a) * ‖ζ⁻¹ ^ (n / 2)‖ₑ *
      packet9TestedCoverLabelMass R A κ b s l =
    (‖ζ⁻¹ ^ (n / 2)‖ₑ * a) * (ENNReal.ofReal (18 * ‖ξ - ζ‖) * packet9TestedCoverLabelMass R A κ b s l)
  ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
