-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialResolvent
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Convergence of reduced finite spatial inverses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

private theorem vacuumPlanar_spatialSection_norm_le
    {I : Type*} [DecidableEq I] (a : I → I → ℂ) (W : Finset I)
    {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ x, Summable fun y => ‖a x y‖)
    (hm : ∀ x, (∑' y, ‖a x y‖) ≤ r) :
    ‖(Matrix.of (fun i j : W => a i.val j.val) : Matrix W W ℂ)‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have h := (Finset.sup_le_iff (a := ⟨r, hr⟩) (s := (Finset.univ : Finset W))
    (f := fun i : W => ∑ j : W, ‖a i.val j.val‖₊)).mpr
  apply h
  intro i _
  change (↑(∑ j : W, ‖a i.val j.val‖₊) : ℝ) ≤ r
  rw [NNReal.coe_sum]
  change (∑ j : W, ‖a i.val j.val‖) ≤ r
  rw [Finset.sum_coe_sort W (fun j => ‖a i.val j‖)]
  exact ((ha i.val).sum_le_tsum W (fun _ _ => norm_nonneg _)).trans (hm i.val)

/-- A strict row reserve provides a nonzero determinant on every
finite spatial restriction. The zero-extended inverse solutions
then converge pointwise to the bounded full-lattice solution. -/
theorem vacuumPlanar_spatialInverse_tendsto_of_rowMass
    {I : Type*} [DecidableEq I] (a : I → I → ℂ) (b v : I → ℂ)
    {r M : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (ha : ∀ x, Summable fun y => ‖a x y‖)
    (hm : ∀ x, (∑' y, ‖a x y‖) ≤ r)
    (hb : ∀ x, ‖b x‖ ≤ M) (hbounded : ∀ x, ‖v x‖ ≤ M)
    (hv : ∀ x, v x = b x - ∑' y, a x y * v y) :
    let A (W : Finset I) : Matrix W W ℂ := fun i j => a i.val j.val
    let B (W : Finset I) : W → ℂ := fun i => b i.val
    let u (W : Finset I) (x : I) :=
      if hx : x ∈ W then ((1 + A W)⁻¹ *ᵥ B W) ⟨x, hx⟩ else 0
    (∀ W, (1 + A W).det ≠ 0) ∧ ∀ x, Tendsto (fun W => u W x) atTop (𝓝 (v x)) := by
  intro A B u
  have hnorm (W : Finset I) : ‖A W‖ ≤ r := vacuumPlanar_spatialSection_norm_le a W hr ha hm
  have hdet (W : Finset I) : IsUnit (1 + A W).det := by
    apply (Matrix.isUnit_iff_isUnit_det (1 + A W)).mp
    have h : ‖-(A W)‖ < 1 := (norm_neg _).trans_lt ((hnorm W).trans_lt hr₁)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h
  refine ⟨fun W => (hdet W).ne_zero, ?_⟩
  let F (W : Finset I) := (1 + A W)⁻¹ *ᵥ B W
  have hEq (W : Finset I) : F W = B W - A W *ᵥ F W := by
    have h : (1 + A W) *ᵥ F W = B W := by
      rw [show F W = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet W),
        Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h
    exact eq_sub_of_add_eq h
  have hF (W : Finset I) : ‖F W‖ ≤ M / (1-r) := by
    have hB : ‖B W‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr (fun i => hb i.val)
    have h : ‖F W‖ ≤ M + r * ‖F W‖ := by
      calc
        _ = ‖B W - A W *ᵥ F W‖ := congrArg norm (hEq W)
        _ ≤ ‖B W‖ + ‖A W *ᵥ F W‖ := norm_sub_le _ _
        _ ≤ M + r * ‖F W‖ := add_le_add hB
          ((Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_right (hnorm W) (norm_nonneg _)))
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).mpr
    linarith
  let L := max M (M / (1-r))
  have hL : 0 ≤ L := hM.trans (le_max_left _ _)
  have hu (W : Finset I) (x : I) :
      u W x = if x ∈ W then b x - ∑ y ∈ W, a x y * u W y else 0 := by
    by_cases hx : x ∈ W
    · rw [ite_eq_left hx, show u W x = F W ⟨x,hx⟩ from dite_eq_left hx]
      have h := congrFun (hEq W) ⟨x,hx⟩
      change F W ⟨x,hx⟩ = b x - ∑ y : W, a x y.val * F W y at h
      rw [h, ← Finset.sum_coe_sort W (fun y => a x y * u W y)]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      rw [show u W y.val = F W y from dite_eq_left y.property]
    · exact (dite_eq_right hx).trans (ite_eq_right hx).symm
  have huM (W : Finset I) (x : I) : ‖u W x‖ ≤ L := by
    by_cases hx : x ∈ W
    · rw [show u W x = F W ⟨x,hx⟩ from dite_eq_left hx]
      exact ((pi_norm_le_iff_of_nonneg (norm_nonneg (F W))).mp le_rfl ⟨x,hx⟩).trans
        ((hF W).trans (le_max_right _ _))
    · rw [show u W x = 0 from dite_eq_right hx, norm_zero]
      exact hL
  exact vacuumPlanar_spatialResolvent_tendsto_of_rowMass a b v u hr hr₁ hL ha hm hv hu huM
    (fun x => (hbounded x).trans (le_max_left _ _))

end TiltedIsing.Impl.RG.Packet3

