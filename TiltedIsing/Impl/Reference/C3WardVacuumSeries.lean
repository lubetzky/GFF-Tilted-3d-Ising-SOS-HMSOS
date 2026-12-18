-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Absolute evaluation of a finite vacuum inverse

The auxiliary activity multiplies the already supplied bare coupling.
A guarded disc containing activity one controls the formal inverse of
the finite vacuum polynomial through Cauchy's formula.
-/

public section

open Filter Metric PowerSeries
open scoped Topology NNReal

namespace TiltedIsing.Impl.Reference

private noncomputable def wardMultilinearSeries {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] (c : ℕ → A) :
    FormalMultilinearSeries ℂ ℂ A :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ _ (c n)

private theorem wardMultilinearSeries_coeff {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] (c : ℕ → A) (n : ℕ) :
    (wardMultilinearSeries c).coeff n = c n := by
  simp [wardMultilinearSeries, FormalMultilinearSeries.coeff,
    ContinuousMultilinearMap.mkPiRing_apply]

private theorem wardHasSum_mul {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (Z Q : PowerSeries A) (x : ℂ) {a b : A}
    (hZ : HasSum (fun n => x^n • coeff n Z) a)
    (hQ : HasSum (fun n => x^n • coeff n Q) b)
    (hnZ : Summable (fun n => ‖x^n • coeff n Z‖))
    (hnQ : Summable (fun n => ‖x^n • coeff n Q‖)) :
    HasSum (fun n => x^n • coeff n (Z*Q)) (a*b) := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnZ hnQ
  have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm hnZ hnQ
  have hcoeff (n : ℕ) :
      x^n • coeff n (Z*Q) = ∑ k ∈ Finset.antidiagonal n,
        (x^k.1 • coeff k.1 Z) * (x^k.2 • coeff k.2 Q) := by
    rw [coeff_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    symm
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add,
      Finset.mem_antidiagonal.mp hk]
  simp only [← hcoeff, hZ.tsum_eq, hQ.tsum_eq] at h hnorm
  exact h ▸ hnorm.of_norm.hasSum

private theorem wardPolynomial_hasSum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (Z : PowerSeries A) (K : ℕ) (hZ : ∀ n ≥ K, coeff n Z = 0) (x : ℂ) :
    HasSum (fun n => x^n • coeff n Z) (∑ n ∈ Finset.range K, x^n • coeff n Z) ∧
      Summable (fun n => ‖x^n • coeff n Z‖) := by
  have hz (n : ℕ) (hn : n ∉ Finset.range K) : x^n • coeff n Z = 0 := by
    rw [hZ n (not_lt.mp (Finset.mem_range.not.mp hn)), smul_zero]
  exact ⟨hasSum_sum_of_ne_finset_zero hz, (hasSum_sum_of_ne_finset_zero
    (fun n hn => by rw [hz n hn, norm_zero])).summable⟩

/-- The formal coefficients of a polynomial inverse are absolutely
summable at activity one whenever the polynomial is invertible on a
closed complex disc of radius greater than one. -/
theorem wardPolynomial_powerSeries_inverse_of_isUnit
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (Z : PowerSeries A) (K : ℕ) (hZ : ∀ n ≥ K, coeff n Z = 0)
    (R : ℝ≥0) (hR : 1 < R)
    (hUnit : ∀ x ∈ closedBall (0 : ℂ) R,
      IsUnit (∑ n ∈ Finset.range K, x^n • coeff n Z)) :
    ∃ Q : PowerSeries A, Q * Z = 1 ∧ Summable (fun n => ‖coeff n Q‖) := by
  let F (x : ℂ) := ∑ n ∈ Finset.range K, x^n • coeff n Z
  let G (x : ℂ) := Ring.inverse (F x)
  have ha : AnalyticOnNhd ℂ F Set.univ :=
    (Finset.range K).analyticOnNhd_fun_sum fun n _ =>
      (analyticOnNhd_id.pow n).smul analyticOnNhd_const
  have hd : DifferentiableOn ℂ G (closedBall (0 : ℂ) R) := by
    intro x hx
    obtain ⟨u, hu⟩ := hUnit x hx
    have hu' : (u : A) = F x := hu
    have hi : AnalyticAt ℂ Ring.inverse (F x) := hu' ▸ analyticAt_inverse (𝕜 := ℂ) u
    exact (hi.comp (ha x trivial)).differentiableAt.differentiableWithinAt
  let p := cauchyPowerSeries G 0 R
  have hp : HasFPowerSeriesOnBall G p 0 R :=
    hd.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  let Q := PowerSeries.mk p.coeff
  have hQr (x : ℂ) (hx : x ∈ eball (0 : ℂ) R) :
      HasSum (fun n => x^n • coeff n Q) (G x) ∧ Summable (fun n => ‖x^n • coeff n Q‖) := by
    have hs := hp.hasSum hx
    have hn := p.summable_norm_apply (show x ∈ eball (0 : ℂ) p.radius from
      (mem_eball.mp hx).trans_le hp.r_le)
    simpa only [Q, coeff_mk, zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff] using And.intro hs hn
  have hOne : (1 : ℂ) ∈ eball (0 : ℂ) R := by
    rw [mem_eball, edist_eq_enorm_sub, sub_zero, enorm_one]
    exact_mod_cast hR
  have hformal : Q * Z = 1 := by
    have hsum : HasFPowerSeriesAt (fun _ : ℂ => (1 : A))
        (wardMultilinearSeries (fun n => coeff n (Q*Z))) 0 := by
      apply hasFPowerSeriesAt_iff.mpr
      have hR₀ : (0 : ℝ) < R := by exact_mod_cast (zero_lt_one.trans hR)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₀] with x hx
      have hx' : x ∈ eball (0 : ℂ) R := by
        rw [mem_eball, edist_eq_enorm_sub, sub_zero]
        exact_mod_cast mem_ball_zero_iff.mp hx
      obtain ⟨hq, hnq⟩ := hQr x hx'
      obtain ⟨hz, hnz⟩ := wardPolynomial_hasSum Z K hZ x
      simp only [wardMultilinearSeries_coeff]
      exact (Ring.inverse_mul_cancel (F x) (hUnit x (ball_subset_closedBall hx))) ▸
        wardHasSum_mul Q Z x hq hz hnq hnz
    have hconst : HasFPowerSeriesAt (fun _ : ℂ => (1 : A))
        (wardMultilinearSeries (fun n => coeff n (1 : PowerSeries A))) 0 := by
      apply hasFPowerSeriesAt_iff.mpr
      exact Eventually.of_forall fun x => by
        simp only [wardMultilinearSeries_coeff]
        have h := wardPolynomial_hasSum (1 : PowerSeries A) 1
          (fun n hn => by simp [PowerSeries.coeff_one, show n ≠ 0 by omega]) x
        simpa using h.1
    have hc := hsum.eq_formalMultilinearSeries hconst
    ext n
    simpa only [wardMultilinearSeries_coeff] using congrArg (fun p => p.coeff n) hc
  exact ⟨Q, hformal, by simpa using (hQr 1 hOne).2⟩

end TiltedIsing.Impl.Reference
