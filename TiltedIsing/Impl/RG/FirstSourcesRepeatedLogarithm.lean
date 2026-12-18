-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesExponentialPolarization
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-! # The ordinary logarithm and repeated Berezin cumulants

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The coefficient below is defined from the original moment
series by the ordinary log(1+z) Taylor powers. Factorial polarization
identifies it with the repeated-input cumulant, retaining the complete
external coefficient algebra.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The order-n coefficient of the ordinary logarithm of a normalized
moment series. The finite coefficient formula also works for a
noncommutative target algebra. -/
noncomputable def firstSourceOrdinaryLogCoefficient {B : Type*}
    [Ring B] [Algebra ℂ B] (f : PowerSeries B) (n : ℕ) : B :=
  ∑ r ∈ (Finset.range (n+1)).erase 0, (((-1 : ℂ)^(r-1))/(r : ℂ)) •
    PowerSeries.coeff n ((f-1)^r)

/-- Normalized moment series of the actual linear functional. -/
noncomputable def firstSourceExternalMomentSeries {A B : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (E : A →ₗ[ℂ] B) (X : A) : PowerSeries B :=
  PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • E (X^n))

theorem firstSourceExponentialPolarization_sub_one {V B : Type*}
    [Fintype V] [Ring B] [Algebra ℂ B] (f : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 1) :
    firstSourceExponentialPolarization (V := V) f - 1 =
      firstSourceExponentialPolarization (V := V) (f-1) := by
  have hc : PowerSeries.constantCoeff f = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hf
  rw [firstSourceExponentialPolarization,firstSourceExternalMomentPolynomial_sub_one _ (by simp [hf])]
  unfold firstSourceExponentialPolarization
  congr 1
  funext S
  by_cases hS : S = ∅
  · subst S
    simp [hc]
  · have hcard : S.card ≠ 0 := by simpa using hS
    simp [hS,map_sub,PowerSeries.coeff_one,hcard]

/-- The labelled logarithm of a normalized exponential generating series
is precisely n! times its ordinary order-n logarithmic coefficient. -/
theorem firstSourceExponentialPolarization_log_coefficient {V B : Type*}
    [Fintype V] [Ring B] [Algebra ℂ B] (f : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 1) :
    (firstSourceExternalLogMomentPolynomial (fun S : Finset V =>
      (S.card.factorial : ℂ) • PowerSeries.coeff S.card f)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V)) =
      ((Fintype.card V).factorial : ℂ) • firstSourceOrdinaryLogCoefficient f (Fintype.card V) := by
  unfold firstSourceExternalLogMomentPolynomial
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  change (∑ r ∈ (Finset.range (Fintype.card V+1)).erase 0,
    ((((-1 : ℂ)^(r-1))/(r : ℂ)) •
      (firstSourceExponentialPolarization (V := V) f-1)^r).coeff
        (firstSourceLabelDegree (Finset.univ : Finset V))) = _
  simp_rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,
    firstSourceExponentialPolarization_sub_one f hf,
    firstSourceExponentialPolarization_pow_coefficient,Finset.card_univ]
  unfold firstSourceOrdinaryLogCoefficient
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact smul_comm _ _ _

/-- Factorial polarization of the actual moment series gives the original
repeated moments. No replacement moment functional is introduced. -/
theorem firstSourceExternalMomentSeries_polarization {A B V : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Fintype V]
    (E : A →ₗ[ℂ] B) (X : A) :
    firstSourceExponentialPolarization (V := V) (firstSourceExternalMomentSeries E X) =
      firstSourceExternalMomentPolynomial (fun S : Finset V => E (X^S.card)) := by
  unfold firstSourceExponentialPolarization firstSourceExternalMomentSeries
  congr 1
  funext S
  simp [smul_smul,Nat.factorial_ne_zero]

/-- The original repeated Gaussian cumulant is the logarithmic Taylor
coefficient of the original Gaussian moment series with exactly n!.
The covariance can be singular and the full external algebra is retained. -/
theorem firstSourceGaussianRepeatedCumulant_log_coefficient {n d m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun _ : Fin m => X) =
      (m.factorial : ℂ) • firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X) m := by
  rw [← firstSourceGaussianExternalLog_coefficient]
  have he (S : Finset (Fin m)) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun _ => X)).prod =
        (S.card.factorial : ℂ) • PowerSeries.coeff S.card
          (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X) := by
    simp [firstSourceExternalMomentSeries,smul_smul,Nat.factorial_ne_zero]
  simp_rw [he]
  simpa using firstSourceExponentialPolarization_log_coefficient
    (V := Fin m) (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X)
      (by simp [firstSourceExternalMomentSeries,← externalCovarianceFunctional_doubled])

/-- Summing all repeated original input tuples with the source's 1/n!
is the ordinary logarithmic coefficient of the actual total insertion.
-/
theorem firstSourceGaussianTupleCumulant_log_coefficient {n d m : ℕ}
    {I : Type*} [Fintype I] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : I → GaussianExternalAlgebra n d) :
    (∑ p : Fin m → I, ((m.factorial : ℂ)⁻¹) •
      gaussianCovarianceJointCumulant C (fun v => X (p v))) =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ i, X i)) m := by
  rw [firstSourceGaussianCumulant_sum_inputs_factorial,
    firstSourceGaussianRepeatedCumulant_log_coefficient,smul_smul]
  simp [Nat.factorial_ne_zero]

end TiltedIsing.Impl.RG
