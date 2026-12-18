-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

/-! # Finite Taylor form of the universal exponential–logarithm identity

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The scalar polynomial computation can be evaluated
at one element of a noncommutative coefficient algebra. Terms of degree
above the requested activity order are removed only after projection.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Ordinary logarithmic Taylor polynomial through degree m. -/
noncomputable def firstSourceUniversalLog (m : ℕ) : Polynomial ℂ :=
  PowerSeries.trunc (m+1) (PowerSeries.log ℂ)

/-- Exponential of that logarithm through activity order m, before
removing its high-degree scalar monomials. -/
noncomputable def firstSourceUniversalExpLog (m : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (m+1),
    Polynomial.C ((r.factorial : ℂ)⁻¹) * firstSourceUniversalLog m ^ r

/-- Powers of the usual logarithmic series have no coefficients below
their power, since the logarithm has zero constant coefficient. -/
theorem firstSource_log_pow_coefficient_zero (i r : ℕ) (hir : i < r) :
    PowerSeries.coeff i (PowerSeries.log ℂ ^ r) = 0 := by
  obtain ⟨g,hg⟩ : (PowerSeries.X : PowerSeries ℂ) ∣ PowerSeries.log ℂ :=
    PowerSeries.X_dvd_iff.mpr PowerSeries.constantCoeff_log
  rw [hg,mul_pow]
  simp [PowerSeries.coeff_X_pow_mul',hir.not_ge]

/-- The finite scalar exponential of the finite logarithm has exactly
the coefficients of 1+X through the prescribed activity order. -/
theorem firstSourceUniversalExpLog_coefficient (m i : ℕ) (hi : i ≤ m) :
    (firstSourceUniversalExpLog m).coeff i = (1+Polynomial.X : Polynomial ℂ).coeff i := by
  have hp (r : ℕ) : (firstSourceUniversalLog m ^ r).coeff i =
      PowerSeries.coeff i (PowerSeries.log ℂ ^ r) := by
    have ht := congrArg (fun p : Polynomial ℂ => p.coeff i)
      (PowerSeries.trunc_trunc_pow (PowerSeries.log ℂ) (m+1) r)
    simpa only [PowerSeries.coeff_trunc,show i < m+1 from by omega,ite_true,
      ← Polynomial.coe_pow,Polynomial.coeff_coe,firstSourceUniversalLog] using ht
  have hs := congrArg (PowerSeries.coeff i) (PowerSeries.subst_exp_log (A := ℂ))
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.log] at hs
  have hf : (∑ᶠ r : ℕ, PowerSeries.coeff r (PowerSeries.exp ℂ) *
      PowerSeries.coeff i (PowerSeries.log ℂ ^ r)) =
      ∑ r ∈ Finset.range (m+1), PowerSeries.coeff r (PowerSeries.exp ℂ) *
        PowerSeries.coeff i (PowerSeries.log ℂ ^ r) := by
    apply finsum_eq_sum_of_support_subset
    intro r hr
    by_contra hn
    have hir : i < r := by have hn' : ¬ r < m+1 := by simpa only [Finset.mem_coe,Finset.mem_range] using hn
                           omega
    exact hr (by simp [firstSource_log_pow_coefficient_zero i r hir])
  simp only [smul_eq_mul] at hs
  rw [hf] at hs
  unfold firstSourceUniversalExpLog
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,hp]
  simpa [PowerSeries.coeff_exp,map_add,PowerSeries.coeff_one,
    PowerSeries.coeff_X,Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_X,
    eq_comm] using hs

end TiltedIsing.Impl.RG
