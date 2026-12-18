-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedLocal

import Mathlib.Tactic

/-! # The selected sourced birth in the colour-count cover -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The two selected-child prices after extracting the common inverse
divisor and the degree allowance. The coefficient is an absolute cover
on the original cutoff. -/
@[expose] noncomputable def packet9FreshSelectedCover
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (τ : ℝ) : SourceWord → Raw :=
  let H (Z : Item5PrimitivePrefix D) : Hist j := fun i => Z.history i.val
  let L := (Item5CenteredState.localState D).prepared (H X)
    (fun e v w => Y.source j e v w - X.source j e v w)
  let R := packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)
  let ζ := 1 + KernelChart.z (H X)
  let ξ := 1 + KernelChart.z (H Y)
  fun e n l p => ((‖L e n l p‖ + (18 * ‖ξ - ζ‖) * ‖R e n l p‖ : ℝ) : ℂ)

/-- The normalized selected cover counts its local and ratio prices
with exactly the same ordered tests at every fixed positive degree. -/
theorem packet9_freshSelectedCover_testedLabelMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m n : ℕ) (F : Item5Cutoff) (τ : ℝ)
    (A : Fin m → CoefficientRgEdge → ℂ) (l : Fin n → JetLeg)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun i => Z.history i.val
    let L := (Item5CenteredState.localState D).prepared (H X)
      (fun e v w => Y.source j e v w - X.source j e v w)
    let R := packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    packet9TestedCoverLabelMass (packet9FreshSelectedCover X Y j F τ) A κ b s l =
      packet9TestedCoverLabelMass L A κ b s l +
        ENNReal.ofReal (18 * ‖ξ - ζ‖) * packet9TestedCoverLabelMass R A κ b s l := by
  intro H L R ζ ξ
  unfold packet9TestedCoverLabelMass
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun e => tsum_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply congrArg ENNReal.ofReal
  have hcoeff :
      ‖packet9FreshSelectedCover X Y j F τ (List.ofFn e) n l x‖ =
        ‖L (List.ofFn e) n l x‖ + (18 * ‖ξ - ζ‖) * ‖R (List.ofFn e) n l x‖ := by
    change ‖((‖L (List.ofFn e) n l x‖ + (18 * ‖ξ - ζ‖) * ‖R (List.ofFn e) n l x‖ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hcoeff]
  ring

/-- Summing the label prices above gives the corresponding tested
positive-field mass, including every even field degree. -/
theorem packet9_freshSelectedCover_testedPositiveCoverMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff) (τ : ℝ)
    (A : Fin m → CoefficientRgEdge → ℂ) {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun i => Z.history i.val
    let L := (Item5CenteredState.localState D).prepared (H X)
      (fun e v w => Y.source j e v w - X.source j e v w)
    let R := packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainder j)
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    packet9TestedPositiveCoverMass (packet9FreshSelectedCover X Y j F τ) A κ b s =
      packet9TestedPositiveCoverMass L A κ b s +
        ENNReal.ofReal (18 * ‖ξ - ζ‖) * packet9TestedPositiveCoverMass R A κ b s := by
  intro H L R ζ ξ
  simp only [← packet9_tsum_testedCoverLabelMass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases he : Even n
  · simp only [he, ite_true]
    exact packet9_freshSelectedCover_testedLabelMass X Y j m (n + 2) F τ A l hb hs
  · simp only [he, ite_false, mul_zero, add_zero]

end TiltedIsing.Impl.RG.Weak51
end
