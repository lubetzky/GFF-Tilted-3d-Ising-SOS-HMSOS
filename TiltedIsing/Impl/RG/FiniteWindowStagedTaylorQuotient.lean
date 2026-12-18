-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Taylor coefficients of the analytic quotient at the Gaussian origin -/

public section

open Filter PowerSeries
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def stagedTaylorSeries {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (F : ℂ → B) : PowerSeries B :=
  PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F 0)

private theorem stagedTaylorSeries_mul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {F G : ℂ → B} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    stagedTaylorSeries (F * G) = stagedTaylorSeries F * stagedTaylorSeries G := by
  ext n
  simp only [stagedTaylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    iteratedDeriv_mul hF.contDiffAt hG.contDiffAt, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hScale : (n.factorial : ℂ)⁻¹ * (n.choose i : ℂ) =
      (i.factorial : ℂ)⁻¹ * ((n-i).factorial : ℂ)⁻¹ := by
    rw [Nat.cast_choose _ hi']
    field_simp [Nat.factorial_ne_zero]
  rw [← map_natCast (algebraMap ℂ B), Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul, hScale]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The Taylor series of a local analytic quotient is the formal quotient
of the Taylor series. The denominator is normalized to one at the origin. -/
theorem stagedTaylorSeries_eq_invOfUnit_mul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {F G Q : ℂ → B} (hF : AnalyticAt ℂ F 0) (hQ : AnalyticAt ℂ Q 0)
    (hOne : F 0 = 1) (hProduct : F * Q =ᶠ[𝓝 0] G) :
    PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n Q 0) =
      (PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n F 0)).invOfUnit 1 *
        PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n G 0) := by
  change stagedTaylorSeries Q = (stagedTaylorSeries F).invOfUnit 1 * stagedTaylorSeries G
  have h0 : constantCoeff (stagedTaylorSeries F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [stagedTaylorSeries, hOne]
  have h := stagedTaylorSeries_mul hF hQ
  have hg : stagedTaylorSeries (F * Q) = stagedTaylorSeries G := by
    ext n
    simp only [stagedTaylorSeries, coeff_mk, hProduct.iteratedDeriv_eq n]
  rw [hg] at h
  rw [h, ← mul_assoc, invOfUnit_mul _ _ (by simpa using h0), one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
