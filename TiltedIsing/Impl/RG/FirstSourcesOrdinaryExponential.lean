-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # The ordinary external-valued formal exponential identity

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Ordinary logarithmic coefficients are defined from the
original moments. This module proves exp(log M)=M in those coefficients,
including a noncommutative coefficient algebra, without declaring an
analytic evaluation of a merely formal identity.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Ordinary logarithmic series, with coefficients defined from the
original normalized moment series. -/
noncomputable def firstSourceOrdinaryLogSeries {B : Type*}
    [Ring B] [Algebra ℂ B] (f : PowerSeries B) : PowerSeries B :=
  PowerSeries.mk (firstSourceOrdinaryLogCoefficient f)

/-- A normalized series minus one has order at least one. -/
theorem firstSource_normalized_high_power {B : Type*} [Ring B]
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1)
    (n r : ℕ) (hnr : n < r) : PowerSeries.coeff n ((f-1)^r) = 0 := by
  obtain ⟨g,hg⟩ : (PowerSeries.X : PowerSeries B) ∣ f-1 := by
    apply PowerSeries.X_dvd_iff.mpr
    simpa only [map_sub,PowerSeries.constantCoeff_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff] using sub_eq_zero.mpr hf
  rw [hg]
  have hc : Commute (PowerSeries.X : PowerSeries B) g := (PowerSeries.commute_X g).symm
  rw [hc.mul_pow,PowerSeries.coeff_X_pow_mul']
  simp [hnr.not_ge]

/-- Equality through order n is preserved under every ordered power. -/
theorem firstSource_power_coeff_congr {B : Type*} [Semiring B]
    (f g : PowerSeries B) (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) (r : ℕ) :
    ∀ k ≤ n, PowerSeries.coeff k (f^r) = PowerSeries.coeff k (g^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro k hk
    rw [pow_succ',pow_succ',PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [h p.1 (by omega),ih p.2 (by omega)]

/-- Finite ordinary logarithmic Taylor polynomials have exactly the
ordinary logarithmic coefficients through their truncation order. -/
theorem firstSourceOrdinaryLog_aeval_coefficient {B : Type*} [Ring B] [Algebra ℂ B]
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1) (n k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff k (Polynomial.aeval (f-1) (firstSourceUniversalLog n)) =
      firstSourceOrdinaryLogCoefficient f k := by
  rw [firstSourceUniversalLog,Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range,map_sum]
  have hc (r : ℕ) : PowerSeries.coeff r (PowerSeries.log ℂ) =
      if r = 0 then 0 else ((-1 : ℂ)^(r-1))/(r : ℂ) := by
    by_cases hr : r = 0
    · subst r; simp
    · simp only [PowerSeries.coeff_log,hr,ite_false,map_div₀,map_pow,map_neg,map_one,map_natCast]
      rw [show r+1 = r-1+2 by omega,pow_add]
      norm_num
  simp only [hc,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,PowerSeries.coeff_smul]
  have he (r : ℕ) : (if r = 0 then 0 else ((-1 : ℂ)^(r-1))/(r : ℂ)) •
      PowerSeries.coeff k ((f-1)^r) =
      if r ≠ 0 then (((-1 : ℂ)^(r-1))/(r : ℂ)) •
        PowerSeries.coeff k ((f-1)^r) else 0 := by
    by_cases hr : r = 0 <;> simp [hr]
  simp_rw [he]
  rw [← Finset.sum_filter]
  unfold firstSourceOrdinaryLogCoefficient
  symm
  apply Finset.sum_subset
  · intro r hr
    simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_filter] at hr ⊢
    omega
  · intro r hr hn
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_erase] at hr hn
    rw [firstSource_normalized_high_power f hf k r (by omega),smul_zero]

/-- The full ordinary exponential of the connected series recovers
every original moment coefficient. This includes all external Grassmann
coordinates, without scalar projection or commutativity assumptions. -/
theorem firstSourceOrdinary_exp_log_coefficient {B : Type*} [Ring B] [Algebra ℂ B]
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), ((r.factorial : ℂ)⁻¹) •
      PowerSeries.coeff n (firstSourceOrdinaryLogSeries f ^ r)) = PowerSeries.coeff n f := by
  let π : PowerSeries B →ₗ[ℂ] B := (PowerSeries.coeff n).restrictScalars ℂ
  have h := firstSourceUniversalExpLog_project_of_high_powers (f-1) π n
    (firstSource_normalized_high_power f hf n)
  simp only [firstSourceUniversalExpLog,map_sum,map_mul,Polynomial.aeval_C,map_pow,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,add_sub_cancel] at h
  change (∑ r ∈ Finset.range (n+1), ((r.factorial : ℂ)⁻¹) •
    PowerSeries.coeff n ((Polynomial.aeval (f-1) (firstSourceUniversalLog n))^r)) = _ at h
  change _ = PowerSeries.coeff n f at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply firstSource_power_coeff_congr _ _ n _ r n le_rfl
  intro k hk
  simpa only [firstSourceOrdinaryLogSeries,PowerSeries.coeff_mk] using
    (firstSourceOrdinaryLog_aeval_coefficient f hf n k hk).symm

end TiltedIsing.Impl.RG
