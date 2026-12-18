-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFiniteTrajectory
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Resummation of the native connected coefficients

The coefficients are those of the actual Majorana partial expectation.
The auxiliary power-series parameter counts the number of insertions
in (6.52), at fixed interaction and fixed dressed covariance.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.TwoBlock

open TiltedIsing.Impl.RG

variable {m : ℕ}

private theorem normedExp_eq_nilpotent {A : Type*} [NormedRing A] [Algebra ℚ A]
    (X : A) (hX : IsNilpotent X) : NormedSpace.exp X = IsNilpotent.exp X := by
  obtain ⟨d, hd⟩ := hX
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hd]
  refine tsum_eq_sum (s := Finset.range d) fun k hk => ?_
  have hdk : d ≤ k := by simpa using hk
  rw [pow_eq_zero_of_le hdk hd, smul_zero]

private theorem logSeries_exp_of_coordinate_summable {A ι : Type*} [Fintype ι]
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    [FiniteDimensional ℂ A] (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] A) (hE : E 1 = 1) (X : A)
    (hsum : ∀ i, Summable fun k => ‖b.coord i
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) k)‖) :
    NormedSpace.exp (∑ i, (∑' k, b.coord i
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) k)) • b i) =
      E (NormedSpace.exp X) := by
  classical
  let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X)
  have hrep (Y : A) : ∑ i, b.coord i Y • b i = Y := by
    simp [Module.Basis.coord_apply]
  have hnorm : Summable fun k => ‖c k‖ := by
    have hmajorant : Summable (fun k => ∑ i, ‖b.coord i (c k)‖ * ‖b i‖) :=
      summable_sum fun i _ => (hsum i).mul_right _
    refine hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    calc
      ‖c k‖ = ‖∑ i, b.coord i (c k) • b i‖ := congrArg norm (hrep _).symm
      _ ≤ ∑ i, ‖b.coord i (c k) • b i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  have htsum : (∑' k, c k) = ∑ i, (∑' k, b.coord i (c k)) • b i := by
    calc
      (∑' k, c k) = ∑' k, ∑ i, b.coord i (c k) • b i :=
        tsum_congr fun k => (hrep (c k)).symm
      _ = ∑ i, ∑' k, b.coord i (c k) • b i :=
        Summable.tsum_finsetSum fun i _ => (hsum i).of_norm.smul_const _
      _ = _ := Finset.sum_congr rfl fun i _ => (hsum i).of_norm.tsum_smul_const _
  let F : A →L[ℂ] A := E.toContinuousLinearMap
  have h := firstSourceFunctional_exp_log_of_summable F hE X hnorm
  change NormedSpace.exp (∑' k, c k) = E (NormedSpace.exp X) at h
  rwa [htsum] at h

private theorem nilpotent_resummation {A ι : Type*} [Fintype ι] [NormedRing A]
    [NormedAlgebra ℂ A] [Algebra ℚ A] [CompleteSpace A] [NormOneClass A] [FiniteDimensional ℂ A]
    (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] A) (hE : E 1 = 1) (X : A) (hX : IsNilpotent X)
    (s : ℂ) (R : A) (hR : IsNilpotent R)
    (hsplit : (∑ i, (∑' k, b.coord i
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) k)) • b i) =
        algebraMap ℂ A s + R)
    (hsum : ∀ i, Summable fun k => ‖b.coord i
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) k)‖) :
    E (IsNilpotent.exp X) = Complex.exp s • IsNilpotent.exp R := by
  have h := logSeries_exp_of_coordinate_summable b E hE X hsum
  have hrad (Y : A) : Y ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℂ A).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  rw [hsplit, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (Algebra.commutes s R) (hrad _) (hrad _), ← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, normedExp_eq_nilpotent R hR, normedExp_eq_nilpotent X hX,
    ← Algebra.smul_def] at h
  exact h.symm

/-- Resummation on the original finite exterior algebra. -/
theorem functional_expTrunc_of_summable (E : Alg m →ₗ[ℂ] Alg m) (hE : E 1 = 1)
    {X : Alg m} (hX : scalarPart X = 0)
    (hsum : ∀ U, Summable fun k => ‖(basis m).coord U
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) k)‖) :
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X)
    let S := ∑ U, (∑' k, (basis m).coord U (c k)) • basis m U
    scalarPart (E (expTrunc X)) = Complex.exp (scalarPart S) ∧
      logNormalized (E (expTrunc X)) = S - algebraMap ℂ (Alg m) (scalarPart S) := by
  classical
  dsimp only
  let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X)
  let S := ∑ U, (∑' k, (basis m).coord U (c k)) • basis m U
  let s := scalarPart S
  let R := S - algebraMap ℂ (Alg m) s
  have hR : scalarPart R = 0 := by simp only [R, map_sub, scalarPart_algebraMap, s, sub_self]
  have hSR : S = algebraMap ℂ (Alg m) s + R := by dsimp only [R]; abel
  letI moduleFinite : FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis m)
  have h := @nilpotent_resummation (Alg m) _ _ (firstSourceFiniteAlgebraNormedRing (Alg m))
    (firstSourceFiniteAlgebraNormedAlgebra (Alg m)) (inferInstance : Algebra ℚ (Alg m))
    (firstSourceFiniteAlgebra_complete (Alg m))
    (firstSourceFiniteAlgebra_normOne (Alg m)) moduleFinite
    (basis m) E hE X (isNilpotent_of_scalarPart_eq_zero hX)
    s R (isNilpotent_of_scalarPart_eq_zero hR) hSR hsum
  have hbare : E (IsNilpotent.exp X) = Complex.exp s • IsNilpotent.exp R := h
  have hexp : E (expTrunc X) = Complex.exp s • expTrunc R := by
    rw [expTrunc_eq_exp hX, expTrunc_eq_exp hR]
    exact hbare
  change scalarPart (E (expTrunc X)) = Complex.exp s ∧ logNormalized (E (expTrunc X)) = R
  rw [hexp]
  constructor
  · rw [map_smul, scalarPart_expTrunc_of_scalarPart_eq_zero hR, smul_eq_mul, mul_one]
  · rw [logNormalized_smul (Complex.exp_ne_zero s), logNormalized_expTrunc hR]

end TiltedIsing.Impl.Reference.TwoBlock

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG

/-- The order of the ordinary logarithm gives the (1/k!) coefficient
of the repeated connected expectation of (6.52). -/
noncomputable def nativeLogCoefficient (n j : ℕ) (V : Alg (pairCount n)) (k : ℕ) :
    Alg (pairCount n) :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (majoranaPartialWick n (finiteCovariance n j (ratio n V)))
      (substitute (preparedPotential n V))) k

/-- Coordinatewise sum of the native connected coefficients, including the vacuum term. -/
noncomputable def nativeLogSum (n j : ℕ) (V : Alg (pairCount n)) : Alg (pairCount n) :=
  ∑ U, (∑' k, (basis (pairCount n)).coord U (nativeLogCoefficient n j V k)) • basis (pairCount n) U

/-- For a summable native connected series, the vacuum is an exponential
and (6.51) equals (6.52) after removing its scalar term. -/
theorem shellIntegral_connected_of_summable (n j : ℕ) (V : Alg (pairCount n))
    (hV : scalarPart V = 0)
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n j V k)‖) :
    scalarPart (shellIntegral n j V) = Complex.exp (scalarPart (nativeLogSum n j V)) ∧
      connectedStep n j V =
        nativeLogSum n j V - algebraMap ℂ (Alg (pairCount n)) (scalarPart (nativeLogSum n j V)) := by
  have hk : scalarPart (kineticPotential n V) = 0 := by
    simp [kineticPotential, scalarPart_apply, ExteriorAlgebra.algebraMapInv]
  have hX : scalarPart (substitute (preparedPotential n V)) = 0 := by
    rw [scalarPart_substitute, preparedPotential, scalarPart_rescaleEven, map_sub, hV, hk, sub_zero]
  exact functional_expTrunc_of_summable _ (majoranaPartialWick_one n _) hX hsum

end TiltedIsing.Impl.Reference.GMT17Native
