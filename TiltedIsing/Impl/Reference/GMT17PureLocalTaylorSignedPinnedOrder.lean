-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedDefectOrder
import Mathlib.Tactic

/-! # Transfer of the rooted majorant to the signed coefficient

The exterior coordinates can be weighted after taking their absolute
values. The positive tuple bound then controls the actual signed order
with the original logarithmic factorial.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

open Classical in
/-- Sum the signed-order estimate over arbitrary nonnegative output
coordinate weights. In the pinned norm the weights are zero on
supports that omit the pin. -/
theorem sum_norm_taylorSupportDefectOrder_le
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) (r : ℕ)
    (v : Finset (Fin (2*taylorJetDim N)) → ℂ)
    (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
    (weight : Finset (Fin (2*taylorJetDim N)) → ℝ≥0∞) :
    let X := fun g : Fin (2*taylorJetDim N) =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let b := monomialBasis (taylorJetDim N)
    let F := fun U =>
      if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
        (∏ i, ENNReal.ofReal ‖v (U i)‖) * ∑ S,
          ENNReal.ofReal ‖b.coord S (P.taylorTupleLiftDefect c0 L N k z U (anchor U))‖ * weight S
      else 0
    (∑ S, ENNReal.ofReal ‖b.coord S (P.taylorSupportDefectOrder c0 L N k z r v anchor)‖ *
      weight S) ≤ (∑ U, F U) / ((r+1).factorial : ℝ≥0∞) := by
  intro X b F
  let H (S : Finset (Fin (2*taylorJetDim N))) (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) :=
    if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
      (∏ i, ENNReal.ofReal ‖v (U i)‖) *
        ENNReal.ofReal ‖b.coord S (P.taylorTupleLiftDefect c0 L N k z U (anchor U))‖
    else 0
  let h := (((r+1).factorial : ℝ≥0∞))⁻¹
  calc
    _ ≤ ∑ S, (h * (∑ U, H S U)) * weight S := by
      refine Finset.sum_le_sum fun S _ => mul_le_mul' ?_ le_rfl
      exact P.ofReal_norm_taylorSupportDefectOrder_readout_le c0 L N k z r v anchor (b.coord S)
    _ = h * ∑ U, ∑ S, H S U * weight S := by
      simp_rw [mul_assoc, Finset.sum_mul]
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      change h * (∑ U, ∑ S, H S U * weight S) = (∑ U, F U) * h
      rw [mul_comm (∑ U, F U) h]
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      unfold H F
      split_ifs <;> simp only [← Finset.mul_sum, mul_assoc, zero_mul, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
