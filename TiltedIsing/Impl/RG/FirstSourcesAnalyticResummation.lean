-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesOrdinaryExponential
public import TiltedIsing.Impl.RG.FirstSourcesBanachSeries
import Mathlib.Tactic

/-! # Analytic evaluation of the ordinary connected exponential

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The formal identity is evaluated only after proving
absolute convergence of both Cauchy-product summations. No scalar
augmentation replaces the external coefficient algebra.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

@[simp] theorem firstSourceOrdinaryLogSeries_zero {B : Type*}
    [Ring B] [Algebra ℂ B] (f : PowerSeries B) :
    PowerSeries.coeff 0 (firstSourceOrdinaryLogSeries f) = 0 := by
  simp [firstSourceOrdinaryLogSeries,firstSourceOrdinaryLogCoefficient]

set_option backward.isDefEq.respectTransparency false in
/-- An absolutely convergent ordinary connected series exponentiates to
the actual original moment series, in the full target Banach algebra.
This is a resummation helper; applications must prove its convergence
hypothesis from their tree bounds. -/
theorem firstSourceOrdinary_exp_log_tsum_of_summable {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1)
    (hlog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient f n‖)) :
    NormedSpace.exp (∑' n, firstSourceOrdinaryLogCoefficient f n) =
      ∑' n, PowerSeries.coeff n f := by
  have hs : Summable (fun n => ‖PowerSeries.coeff n (firstSourceOrdinaryLogSeries f)‖) := by
    simpa only [firstSourceOrdinaryLogSeries,PowerSeries.coeff_mk] using hlog
  have he := firstSourceBanachSeries_exp_tsum (firstSourceOrdinaryLogSeries f) hs
  have hcoeff (n : ℕ) : PowerSeries.coeff n (firstSourceOrdinaryLogSeries f) =
      firstSourceOrdinaryLogCoefficient f n := by simp [firstSourceOrdinaryLogSeries]
  simp only [hcoeff] at he
  rw [he]
  apply tsum_congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun r hr => ?_)]
  · exact firstSourceOrdinary_exp_log_coefficient f hf n
  · have hnr : n < r := by simpa using Nat.lt_of_not_ge (show ¬ r ≤ n from by simpa using hr)
    have hz : PowerSeries.constantCoeff (firstSourceOrdinaryLogSeries f) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff,firstSourceOrdinaryLogSeries_zero]
    have hh := firstSource_normalized_high_power (firstSourceOrdinaryLogSeries f+1)
      (by simp [hz]) n r hnr
    rw [show PowerSeries.coeff n (firstSourceOrdinaryLogSeries f ^ r) = 0 from by
      simpa only [add_sub_cancel_right] using hh,smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The resummed connected coefficients of the original normalized
continuous functional recover its actual exponential moment. The
logarithm is computed from those moments by ordinary Taylor powers.
The summability premise is explicitly an ingredient for applications,
not a source-node hypothesis. -/
theorem firstSourceFunctional_exp_log_of_summable {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (E : A →L[ℂ] B) (hE : E 1 = 1) (X : A)
    (hlog : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap X) n‖)) :
    NormedSpace.exp (∑' n, firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E.toLinearMap X) n) = E (NormedSpace.exp X) := by
  rw [firstSourceOrdinary_exp_log_tsum_of_summable _ (by
    simp [firstSourceExternalMomentSeries,hE]) hlog]
  have hm := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map E E.continuous
  simpa only [Function.comp_def,map_smul,firstSourceExternalMomentSeries,PowerSeries.coeff_mk,
    ContinuousLinearMap.coe_coe] using hm.tsum_eq

end TiltedIsing.Impl.RG
