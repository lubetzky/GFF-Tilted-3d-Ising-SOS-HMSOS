-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import Mathlib.Tactic

/-! # Evaluation at one of an ordinary formal activity exponential -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

/-- The formal exponential in one activity variable, coefficient by
coefficient. If the input has no constant term the cutoff in each
coefficient removes exactly the powers that cannot contribute. -/
@[expose] noncomputable def vacuumPlanarSpatial_activityExp {B : Type*}
    [Ring B] [Algebra ℂ B] (f : PowerSeries B) : PowerSeries B :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n+1),
    ((k.factorial : ℂ)⁻¹) • PowerSeries.coeff n (f^k)

/-- The powers exceeding the activity degree do not contribute. -/
theorem vacuumPlanarSpatial_activityCoeff_pow_eq_zero
    {B : Type*} [Ring B] (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 0)
    (n k : ℕ) (h : n < k) :
    PowerSeries.coeff n (f^k) = 0 := by
  have hn : PowerSeries.coeff 0 (f+1) = 1 := by
    simp only [map_add, hf, PowerSeries.coeff_one, ite_true, zero_add]
  simpa only [add_sub_cancel_right] using firstSource_normalized_high_power (f+1) hn n k h

/-- Formal exponentiation of the connected activity series gives the
original moment series, at every coefficient. -/
theorem vacuumPlanarSpatial_activityExp_logSeries
    {B : Type*} [Ring B] [Algebra ℂ B] (f : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 1) :
    vacuumPlanarSpatial_activityExp (firstSourceOrdinaryLogSeries f) = f := by
  ext n
  simpa only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk] using
    firstSourceOrdinary_exp_log_coefficient f hf n

/-- Evaluation at one of the formal activity exponential is a
genuine sum. The expanded Cauchy coefficients are absolutely
summable jointly in activity degree and exponential power. -/
theorem vacuumPlanarSpatial_activityExp_hasSum_of_summable
    {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : PowerSeries B) (h0 : PowerSeries.coeff 0 f = 0)
    (h : Summable (fun n => ‖PowerSeries.coeff n f‖)) :
    HasSum (fun n => PowerSeries.coeff n (vacuumPlanarSpatial_activityExp f))
      (NormedSpace.exp (∑' n, PowerSeries.coeff n f)) := by
  let row (k n : ℕ) := ((k.factorial : ℂ)⁻¹) • PowerSeries.coeff n (f^k)
  let E : (Σ _ : ℕ, ℕ) ≃ ℕ × ℕ :=
    { toFun := fun p => (p.2,p.1), invFun := fun p => ⟨p.2,p.1⟩
      left_inv := fun p => by cases p; rfl
      right_inv := fun p => by cases p; rfl }
  have hj : Summable (fun x : ℕ × ℕ => row x.1 x.2) :=
    (firstSourceBanachSeries_exp_absolute f h).of_norm
  have hs : Summable (fun x : Σ _ : ℕ, ℕ => row x.2 x.1) := E.summable_iff.mpr hj
  have hf (n : ℕ) : HasSum (fun k => row k n)
      (PowerSeries.coeff n (vacuumPlanarSpatial_activityExp f)) := by
    have hn : Summable (fun k => row k n) := hs.sigma_factor n
    apply hn.hasSum_iff.mpr
    calc
      _ = ∑ k ∈ Finset.range (n+1), row k n :=
        tsum_eq_sum (fun k hk => by
          have hnk : n < k := by
            rw [Finset.mem_range, not_lt] at hk
            omega
          simp only [row, vacuumPlanarSpatial_activityCoeff_pow_eq_zero f h0 n k hnk, smul_zero])
      _ = _ := by simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, row]
  have hSum : HasSum (fun n => PowerSeries.coeff n (vacuumPlanarSpatial_activityExp f))
      (∑' x : Σ _ : ℕ, ℕ, row x.2 x.1) := hs.hasSum.sigma hf
  refine hSum.summable.hasSum_iff.mpr ?_
  calc
    _ = ∑' n, ∑' k, row k n := tsum_congr (fun n => (hf n).tsum_eq.symm)
    _ = _ := (firstSourceBanachSeries_exp_tsum f h).symm

end TiltedIsing.Impl.RG.Packet3

