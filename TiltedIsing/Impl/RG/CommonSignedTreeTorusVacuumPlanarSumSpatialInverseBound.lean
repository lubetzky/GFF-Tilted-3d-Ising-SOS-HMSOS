-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
import Mathlib.Tactic

/-! # One entry bound for all columns of the spatial absorption -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Matrix Matrix.Norms.Operator

/-- A strict absolute row bound controls every entry of the finite
spatial resolvent applied to a bounded covariance column. This bound
is uniform in both endpoint positions and the spatial section. -/
theorem vacuumPlanarSpatial_inverseEntries_le_of_rowMass
    {I : Type*} [DecidableEq I] (a b : I → I → ℂ)
    {r M : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (ha : ∀ x, Summable (fun y => ‖a x y‖))
    (haMass : ∀ x, (∑' y, ‖a x y‖) ≤ r)
    (hb : ∀ x y, ‖b x y‖ ≤ M) (V : Finset I) (x y : V) :
    let A : Matrix V V ℂ := Matrix.of (fun i k => a i.val k.val)
    ‖((1 + A)⁻¹ *ᵥ (fun k : V => b k.val y.val)) x‖ ≤ M / (1-r) := by
  intro A
  let B : V → ℂ := fun k => b k.val y.val
  let F := (1 + A)⁻¹ *ᵥ B
  have hA : ‖A‖ ≤ r := vacuumPlanar_spatialSection_norm_le a V hr ha haMass
  have hdet : IsUnit (1 + A).det := by
    apply (Matrix.isUnit_iff_isUnit_det (1 + A)).mp
    have h : ‖-A‖ < 1 := (norm_neg A).trans_lt (hA.trans_lt hr₁)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h
  have hEq : F = B - A *ᵥ F := by
    have hh : (1 + A) *ᵥ F = B := by
      rw [show F = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hh
    exact eq_sub_of_add_eq hh
  have hB : ‖B‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr (fun i => hb i.val y.val)
  have hNorm : ‖F‖ ≤ M + r * ‖F‖ := calc
    _ = ‖B - A *ᵥ F‖ := congrArg norm hEq
    _ ≤ ‖B‖ + ‖A *ᵥ F‖ := norm_sub_le _ _
    _ ≤ M + r * ‖F‖ := add_le_add hB
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have hfinal : ‖F‖ ≤ M / (1-r) := (le_div_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith)
  exact ((pi_norm_le_iff_of_nonneg (norm_nonneg F)).mp le_rfl x).trans hfinal

end TiltedIsing.Impl.RG.Packet3

