-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesFormalExponential
public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
import Mathlib.Tactic

/-! # Projecting the universal exponential identity to an activity coefficient

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Polynomial evaluation at one element makes sense
in the noncommutative exterior coefficient algebra. High powers vanish
only in the requested squarefree coefficient, not in the whole algebra.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A linear activity projection annihilating high powers permits the
finite universal exp/log identity in any complex algebra. This internal
helper is instantiated with a proved Gaussian coefficient projection. -/
theorem firstSourceUniversalExpLog_project_of_high_powers
    {A B : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup B] [Module ℂ B]
    (a : A) (π : A →ₗ[ℂ] B) (m : ℕ) (hhigh : ∀ r, m < r → π (a^r) = 0) :
    π (Polynomial.aeval a (firstSourceUniversalExpLog m)) = π (1+a) := by
  let P := firstSourceUniversalExpLog m - (1+Polynomial.X)
  have hp (r : ℕ) (hr : r ≤ m) : P.coeff r = 0 := by
    simp only [P,Polynomial.coeff_sub,firstSourceUniversalExpLog_coefficient m r hr,sub_self]
  have hz : π (Polynomial.aeval a P) = 0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,map_sum]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul]
    by_cases h : r ≤ m
    · rw [hp r h,zero_smul]
    · rw [hhigh r (by omega),smul_zero]
  have he : Polynomial.aeval a P = Polynomial.aeval a (firstSourceUniversalExpLog m) - (1+a) := by
    simp [P]
  rwa [he,map_sub,sub_eq_zero] at hz

/-- The squarefree projection of a high power of a normalized actual
moment polynomial vanishes: there is no surjection to more blocks
than there are original vertex labels. -/
theorem firstSourceExternalMomentPolynomial_high_power_coefficient {V A : Type*}
    [Fintype V] [Ring A] (moment : Finset V → A) (hm : moment ∅ = 1)
    (r : ℕ) (hr : Fintype.card V < r) :
    ((firstSourceExternalMomentPolynomial moment-1)^r).coeff
      (firstSourceLabelDegree (Finset.univ : Finset V)) = 0 := by
  rw [firstSourceExternalMomentPolynomial_sub_one moment hm,
    firstSourceExternalMomentPolynomial_pow_coefficient_surjective _ (by simp)]
  apply Finset.sum_eq_zero
  intro f hf
  have hn : ¬ Function.Surjective f := by
    intro hs
    have hh := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_fin] at hh
    omega
  simp only [hn,ite_false]

/-- Evaluation of the scalar logarithmic Taylor polynomial is exactly
our external-valued logarithm, with the source's ordered coefficients. -/
theorem firstSourceUniversalLog_aeval {V A : Type*} [Fintype V] [Ring A] [Algebra ℂ A]
    (moment : Finset V → A) :
    Polynomial.aeval (firstSourceExternalMomentPolynomial moment-1)
      (firstSourceUniversalLog (Fintype.card V)) = firstSourceExternalLogMomentPolynomial moment := by
  classical
  rw [firstSourceUniversalLog,Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range]
  have hc (r : ℕ) : PowerSeries.coeff r (PowerSeries.log ℂ) =
      if r = 0 then 0 else ((-1 : ℂ)^(r-1))/(r : ℂ) := by
    by_cases hr : r = 0
    · subst r
      simp
    · simp only [PowerSeries.coeff_log,hr,ite_false,map_div₀,map_pow,map_neg,map_one,map_natCast]
      rw [show r+1 = r-1+2 by omega,pow_add]
      norm_num
  simp_rw [hc,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  rw [← Finset.sum_erase_add _ _ (show 0 ∈ Finset.range (Fintype.card V+1) by simp)]
  simp only [ite_true,zero_smul,add_zero]
  unfold firstSourceExternalLogMomentPolynomial
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 := (Finset.mem_erase.mp hr).1
  simp only [hr0,ite_false]

/-- The finite exponential of the actual external-valued logarithm
recovers the normalized moment polynomial at the complete squarefree
activity coefficient, at every order. -/
theorem firstSourceExternalMoment_exp_log_coefficient {V A : Type*}
    [Fintype V] [Ring A] [Algebra ℂ A] (moment : Finset V → A) (hm : moment ∅ = 1) :
    (∑ r ∈ Finset.range (Fintype.card V+1),
      ((r.factorial : ℂ)⁻¹) • (firstSourceExternalLogMomentPolynomial moment)^r).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      (firstSourceExternalMomentPolynomial moment).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) := by
  let π : AddMonoidAlgebra A (V →₀ ℕ) →ₗ[ℂ] A :=
    { toFun := fun p => p.coeff (firstSourceLabelDegree (Finset.univ : Finset V))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he := firstSourceUniversalExpLog_project_of_high_powers
    (firstSourceExternalMomentPolynomial moment-1) π (Fintype.card V)
    (firstSourceExternalMomentPolynomial_high_power_coefficient moment hm)
  simp only [firstSourceUniversalExpLog,map_sum,map_mul,Polynomial.aeval_C,map_pow,
    firstSourceUniversalLog_aeval,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
    add_sub_cancel] at he
  change π (∑ r ∈ Finset.range (Fintype.card V+1),
    ((r.factorial : ℂ)⁻¹) • (firstSourceExternalLogMomentPolynomial moment)^r) =
      π (firstSourceExternalMomentPolynomial moment)
  rw [map_sum]
  exact he

end TiltedIsing.Impl.RG
