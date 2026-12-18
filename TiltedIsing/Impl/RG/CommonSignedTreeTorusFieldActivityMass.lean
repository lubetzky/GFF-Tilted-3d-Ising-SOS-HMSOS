-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! # Absolute coefficient mass of finite-volume activity series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

/-- The absolute coefficient mass of the activity exponential is
bounded by the real exponential of the original absolute mass. -/
theorem physicalActivityExp_normMass_le
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (P : PowerSeries B) (hP : Summable (fun n => ‖PowerSeries.coeff n P‖)) :
    let f := vacuumPlanarSpatial_activityExp P
    Summable (fun n => ‖PowerSeries.coeff n f‖) ∧
      (∑' n, ‖PowerSeries.coeff n f‖) ≤ Real.exp (∑' n, ‖PowerSeries.coeff n P‖) := by
  intro f
  let row (k n : ℕ) := ‖((k.factorial : ℂ)⁻¹) • PowerSeries.coeff n (P^k)‖
  have hJoint : Summable (fun x : ℕ × ℕ => row x.1 x.2) :=
    firstSourceBanachSeries_exp_absolute P hP
  have hSwap : Summable (fun x : ℕ × ℕ => row x.2 x.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hJoint
  have hRow := (summable_prod_of_nonneg
    (f := fun x : ℕ × ℕ => row x.2 x.1) (fun _ => norm_nonneg _)).mp hSwap
  have hLe (n : ℕ) : ‖PowerSeries.coeff n f‖ ≤ ∑' k, row k n := by
    rw [show PowerSeries.coeff n f =
      ∑ k ∈ Finset.range (n+1), ((k.factorial : ℂ)⁻¹) • PowerSeries.coeff n (P^k) by
      simp only [f,vacuumPlanarSpatial_activityExp,PowerSeries.coeff_mk]]
    exact (norm_sum_le _ _).trans ((hRow.1 n).sum_le_tsum _ (fun _ _ => norm_nonneg _))
  have hs := hRow.2.of_nonneg_of_le (fun _ => norm_nonneg _) hLe
  let C := ∑' n, ‖PowerSeries.coeff n P‖
  have hSwapSum : (∑' n, ∑' k, row k n) = ∑' k, ∑' n, row k n := hJoint.tsum_comm
  have hInner : Summable (fun k => ∑' n, row k n) :=
    ((summable_prod_of_nonneg
      (f := fun x : ℕ × ℕ => row x.1 x.2) (fun _ => norm_nonneg _)).mp hJoint).2
  have hTerm (k : ℕ) : (∑' n, row k n) ≤ C^k / (k.factorial : ℝ) := by
    simp only [row, norm_smul, tsum_mul_left, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (firstSourceBanachSeries_pow_norm_le P hP k) (by positivity)
  have hExp : Summable (fun k : ℕ => C^k / (k.factorial : ℝ)) :=
    NormedSpace.expSeries_div_summable C
  have hEval : (∑' k : ℕ, C^k / (k.factorial : ℝ)) = Real.exp C := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact ⟨hs, (hs.tsum_le_tsum hLe hRow.2).trans
    (hSwapSum.trans_le ((hInner.tsum_le_tsum hTerm hExp).trans_eq hEval))⟩

/-- The absolute coefficient mass of a Cauchy product is bounded by
the product of the two absolute masses. -/
theorem physicalActivityProduct_normMass_le
    {B : Type*} [NormedRing B] [CompleteSpace B] (f g : PowerSeries B)
    (hf : Summable (fun n => ‖PowerSeries.coeff n f‖))
    (hg : Summable (fun n => ‖PowerSeries.coeff n g‖)) :
    Summable (fun n => ‖PowerSeries.coeff n (f*g)‖) ∧
      (∑' n, ‖PowerSeries.coeff n (f*g)‖) ≤
        (∑' n, ‖PowerSeries.coeff n f‖) * (∑' n, ‖PowerSeries.coeff n g‖) := by
  have hm := summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have hLe (n : ℕ) : ‖PowerSeries.coeff n (f*g)‖ ≤
      ∑ a ∈ Finset.antidiagonal n, ‖PowerSeries.coeff a.1 f‖ * ‖PowerSeries.coeff a.2 g‖ := by
    rw [PowerSeries.coeff_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_mul_le _ _)
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hLe
  refine ⟨hs, (hs.tsum_le_tsum hLe hm).trans_eq ?_⟩
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => ‖PowerSeries.coeff n f‖) (g := fun n => ‖PowerSeries.coeff n g‖)
    (by simpa only [Real.norm_eq_abs, abs_norm] using hf)
    (by simpa only [Real.norm_eq_abs, abs_norm] using hg)).symm

end TiltedIsing.Impl.RG.Packet3

