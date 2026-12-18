-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Exact finite-coefficient expansion of the shell partition

At a fixed joint multi-index only finitely many incoming actions
can occur. The factorial multiplying each ordered decomposition is
the exponential coefficient of the formal shell operation.
-/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The exponential part of the shell expansion is the finite sum of
ordered decompositions into incoming joint coefficients. The term of
length one is the incoming coefficient acted on by the shell map. -/
theorem referenceUV_formalShellPartition_coeff_finite {V A B : Type*}
    [DecidableEq V] [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (E : A →ₗ[ℂ] B) (W : MvPowerSeries V A) (hW : W.constantCoeff = 0)
    (d : V →₀ ℕ) :
    coeff d (referenceUV_multivariateSeriesMap E.toAddMonoidHom
      (referenceUV_formalSourceExp W)) =
      ∑ s ∈ Finset.range (d.degree+1), ((s.factorial : ℂ)⁻¹) •
        ∑ a ∈ Finset.finsuppAntidiag (Finset.range s) d,
          E (∏ i ∈ Finset.range s, coeff (a i) W) := by
  change E (coeff d ((PowerSeries.exp A).subst W)) = _
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hW)]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d.degree+1))]
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [PowerSeries.coeff_exp, IsScalarTower.algebraMap_apply ℚ ℂ A,
      smul_eq_mul, ← Algebra.smul_def (R := ℂ), map_smul, coeff_pow, map_sum]
    simp [one_div]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hlarge
    have hz : coeff d (W^s) = 0 :=
      coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [pow_one, hW]) (by omega)
    exact hs (by dsimp only; rw [hz, smul_zero])

/-- After the finite sum for the shell partition, the same joint
coefficient of its logarithm is the finite logarithm polynomial.
This keeps the formal logarithm's coefficients and signs. -/
theorem referenceUV_formalSourceShellStep_coeff_finite {V A B : Type*}
    [CommRing A] [CommRing B] [Algebra ℂ B] [Algebra ℚ A] [Algebra ℚ B]
    [IsScalarTower ℚ ℂ B]
    (E : A →+ B) (hE : E 1 = 1) (W : MvPowerSeries V A) (hW : W.constantCoeff = 0)
    (d : V →₀ ℕ) :
    let Z := referenceUV_multivariateSeriesMap E (referenceUV_formalSourceExp W)
    coeff d (referenceUV_formalSourceShellStep E W) =
      coeff d (referenceUV_finiteLog d.degree (Z-1)) := by
  dsimp only
  have hZ : (referenceUV_multivariateSeriesMap E (referenceUV_formalSourceExp W)).constantCoeff =
      1 := by
    change E ((PowerSeries.exp A).subst W).constantCoeff = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hW,
      PowerSeries.constantCoeff_exp, map_one, hE]
  exact referenceUV_formalSourceLog_coeff_eq_finiteLog _ hZ d d.degree le_rfl

end TiltedIsing.Impl.RG
