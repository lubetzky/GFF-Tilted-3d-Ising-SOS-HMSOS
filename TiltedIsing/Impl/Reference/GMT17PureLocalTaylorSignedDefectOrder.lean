-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCornerReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectWeight
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
import Mathlib.Tactic

/-! # Signed shell defects by connected order

Each tuple has the product of its complex incoming coefficients.
Absolute summation drops the phases only after the planar and torus
terms have been subtracted on the common tuple.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

open Classical in
/-- The order (r+1) signed shell defect with its connected factorial,
restricted to the even nonempty supports with admissible anchors. -/
@[expose] noncomputable def taylorSupportDefectOrder (P : GMT20Parameters)
    (c0 L : ℝ) (N k : ℕ) (z : ℂ) (r : ℕ)
    (v : Finset (Fin (2*taylorJetDim N)) → ℂ)
    (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  let X := fun g : Fin (2*taylorJetDim N) =>
    (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
  ((r+1).factorial : ℂ)⁻¹ • ∑ U,
    if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
      (∏ i, v (U i)) • P.taylorTupleLiftDefect c0 L N k z U (anchor U)
    else 0

open Classical in
/-- At one order the absolute tuple majorant also bounds the
actual signed coefficient, with the same factorial and volume. -/
theorem ofReal_norm_taylorSupportDefectOrder_readout_le
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) (r : ℕ)
    (v : Finset (Fin (2*taylorJetDim N)) → ℂ)
    (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
    (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) :
    let X := fun g : Fin (2*taylorJetDim N) =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let F := fun U =>
      if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
        (∏ i, ENNReal.ofReal ‖v (U i)‖) *
          ENNReal.ofReal ‖p (P.taylorTupleLiftDefect c0 L N k z U (anchor U))‖
      else 0
    ENNReal.ofReal ‖p (P.taylorSupportDefectOrder c0 L N k z r v anchor)‖ ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ * ∑ U, F U := by
  intro X F
  simp only [taylorSupportDefectOrder, map_smul, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), ENNReal.ofReal_natCast]
  apply mul_le_mul' le_rfl
  rw [map_sum]
  refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Finset.sum_le_sum fun U _ => ?_
  change ENNReal.ofReal ‖p (if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧
      anchor U i ∈ (U i).image X then
      (∏ i, v (U i)) • P.taylorTupleLiftDefect c0 L N k z U (anchor U) else 0)‖ ≤ F U
  unfold F
  split_ifs <;> simp only [map_zero, norm_zero, ENNReal.ofReal_zero, map_smul, smul_eq_mul,
    norm_mul, norm_prod, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _), le_refl]

open Classical in
/-- The signed series of any such test has the same volume-normalized
bound as the sum of the positive absolute tuple weights. -/
theorem ofReal_norm_tsum_taylorSupportDefectOrder_readout_le
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ)
    (v : Finset (Fin (2*taylorJetDim N)) → ℂ)
    (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
    (p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ) :
    let ℓ := L / (2 : ℝ)^k
    let X := fun g : Fin (2*taylorJetDim N) =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let F := fun r U =>
      if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor r U i ∈ (U i).image X then
        (∏ i, ENNReal.ofReal ‖v (U i)‖) *
          ENNReal.ofReal ‖p (P.taylorTupleLiftDefect c0 L N k z U (anchor r U))‖
      else 0
    ENNReal.ofReal ‖∑' r, p (P.taylorSupportDefectOrder c0 L N k z r v (anchor r))‖ /
        ENNReal.ofReal ℓ ^ 2 ≤
      ∑' r, ((r+1).factorial : ℝ≥0∞)⁻¹ * ((∑ U, F r U) / ENNReal.ofReal ℓ ^ 2) := by
  intro ℓ X F
  change _ * (ENNReal.ofReal ℓ ^ 2)⁻¹ ≤ ∑' r, ((r+1).factorial : ℝ≥0∞)⁻¹ *
    ((∑ U, F r U) * (ENNReal.ofReal ℓ ^ 2)⁻¹)
  refine (mul_le_mul' (ofReal_norm_tsum_le _) le_rfl).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [← mul_assoc]
  exact mul_le_mul' (P.ofReal_norm_taylorSupportDefectOrder_readout_le c0 L N k z r v (anchor r) p) le_rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
