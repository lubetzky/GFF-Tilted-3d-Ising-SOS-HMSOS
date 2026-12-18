-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVResummation
import all TiltedIsing.Impl.Reference.C3WardUVPartition
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation
import all TiltedIsing.Impl.Reference.C3MarkedGaussianComposition
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.Reference.C3WardVacuumSeries
import Mathlib.Tactic

/-! # Guarded finite resummation at the original bare coupling -/

public section

open MvPowerSeries Metric

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

attribute [local instance] markedFinite markedNormedRing markedComplete

noncomputable local instance wardAbsoluteNormedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

private theorem wardVertex_activity (G : AdaptedInfraredCutoffData) (x g : ℂ) (L : ℝ) (N : ℤ) :
    gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian (x*g) L N =
      x • gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N := by
  unfold gmt20NativeUVVertex
  dsimp only
  rw [smul_smul, mul_div_assoc]

private theorem wardVacuumWeight_isUnit {m : ℕ} (V : Alg m) (hV : scalarPart V ≠ 0) :
    IsUnit V := by
  let W : Packet7C3MarkedWeight m := ⟨V, 0, 0, 0⟩
  let I := (scalarPart V)⁻¹ • ∑ k ∈ Finset.range (4*m+1), (1 - (scalarPart V)⁻¹ • V)^k
  exact ⟨⟨V, I, marked_geom_inverse V hV, left_inverse_markedOrdinary W hV⟩, rfl⟩

private theorem wardUVPartition_polynomial
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let K := 4*irDim (gmt20NativeUVRadius N) L+2
    (∀ n ≥ K, PowerSeries.coeff n (read Z) = 0 ∧
      (∀ i, PowerSeries.coeff n (read (D i Z)) = 0) ∧
      PowerSeries.coeff n (read (D 0 (D 1 Z))) = 0) ∧
    ∀ x : ℂ, (∑ n ∈ Finset.range K, x^n • PowerSeries.coeff n (read Z)) =
      gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian (x*g) L N := by
  intro Z R read D K
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile c L N
  let E := (gmt20NativeRestrictModes b c L).toLinearMap.comp (partialWick C)
  let V := substitute (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)
  have hV : scalarPart V = 0 := nativeExponent_scalar_zero
    (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
  have hzero (n p q : ℕ) (hn : K ≤ n) :
      R (coeff (Finsupp.single none n + Finsupp.single (some 0) p +
        Finsupp.single (some 1) q) Z) = 0 := by
    rw [wardUVPartition_coeff]
    change E (substitute (_ * _ * _)) = 0
    simp only [map_mul, map_smul, map_pow]
    change E (((n.factorial : ℂ)⁻¹ • V^n) * _ * _) = 0
    have hp : V^n = 0 :=
      pow_eq_zero_of_scalarPart_eq_zero_of_le hV (by dsimp only [K] at hn; omega)
    rw [hp, smul_zero, zero_mul, zero_mul, map_zero]
  have hcoupling (n : ℕ) : PowerSeries.coeff n (read Z) =
      E ((n.factorial : ℂ)⁻¹ • V^n) := by
    simp only [read, PowerSeries.coeff_map, referenceUV_coeff_couplingRestriction,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h := wardUVPartition_coeff G g L N ω a n 0 0
    dsimp only at h
    simp only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul, mul_one] at h
    change R (coeff (Finsupp.single none n) Z) =
      E (substitute ((n.factorial : ℂ)⁻¹ •
        (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)^n)) at h
    rw [h, map_smul, map_pow]
  refine ⟨fun n hn => ?_, fun x => ?_⟩
  · refine ⟨?_, fun i => ?_, ?_⟩
    · simpa only [read, PowerSeries.coeff_map, referenceUV_coeff_couplingRestriction,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Finsupp.single_zero, add_zero] using hzero n 0 0 hn
    · change R (PowerSeries.coeff n (referenceUV_restrictedSourceDerivative i Z)) = 0
      rw [referenceUV_coeff_restrictedSourceDerivative]
      fin_cases i
      · change R (coeff (Finsupp.single none n + Finsupp.single (some (0 : Fin 2)) 1) Z) = 0
        simpa only [Finsupp.single_zero, add_zero] using hzero n 1 0 hn
      · change R (coeff (Finsupp.single none n + Finsupp.single (some (1 : Fin 2)) 1) Z) = 0
        simpa only [Finsupp.single_zero, add_zero] using hzero n 0 1 hn
    · change R (PowerSeries.coeff n (referenceUV_couplingRestriction (pderiv (some 0) (pderiv (some 1) Z)))) = 0
      rw [referenceUV_coeff_restrictedTwoSourceDerivative Z (by decide : (0 : Fin 2) ≠ 1)]
      exact hzero n 1 1 hn
  · change (∑ n ∈ Finset.range K, x^n • PowerSeries.coeff n (read Z)) =
      E (expTrunc (substitute (gmt20NativeUVVertex (packet7C3Parameters G)
        packet7C3UVProfile packet7Gaussian (x*g) L N)))
    rw [wardVertex_activity, map_smul, expTrunc, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [hcoupling, smul_pow]
    change x^n • E ((n.factorial : ℂ)⁻¹ • V^n) = E ((n.factorial : ℂ)⁻¹ • (x^n • V^n))
    simp only [map_smul, smul_smul, mul_comm]

/-- A vacuum guard on the activity disc discharges absolute convergence
of all three finite marked formal logarithms. The insertion directions,
including the two density calibrations, are held fixed in this disc. -/
theorem packet7C3WardUVPartition_summable_of_vacuum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian (x*g) L N) ≠ 0) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    (∀ i, Summable fun r => ‖PowerSeries.coeff r (read (D i S))‖) ∧
      (Summable fun r => ‖PowerSeries.coeff r (read (D 0 (D 1 S)))‖) := by
  intro Z R read D S
  obtain ⟨hp, hEval⟩ := wardUVPartition_polynomial G g L N ω a
  let K := 4*irDim (gmt20NativeUVRadius N) L+2
  obtain ⟨Q, hQ, hnQ⟩ := wardPolynomial_powerSeries_inverse_of_isUnit (read Z) K
    (fun n hn => (hp n hn).1) (3/2) (by norm_num) (fun x hx => by
      have he := hEval x
      change (∑ n ∈ Finset.range K, x^n • PowerSeries.coeff n (read Z)) =
        gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile (packet7InitialRadius G)
          packet7Gaussian (x*g) L N at he
      have hu := wardVacuumWeight_isUnit _ (hVac x (by simpa using hx))
      exact Eq.mpr (congrArg (fun W : Alg (irDim (packet7InitialRadius G) L) => IsUnit W) he) hu)
  change Q * read Z = 1 at hQ
  have hZ : Z.constantCoeff = 1 := packet7C3WardUVPartition_constant G g L N ω a
  have hproduct (i : Fin 2) : read (D i Z) = read Z * read (D i S) := by
    obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
    have h := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hZ) (some i)
    simpa only [hz, referenceUV_couplingRestriction, D, S, read, map_mul] using
      congrArg (PowerSeries.map R.toRingHom) h
  have hmix : read (D 0 (D 1 Z)) =
      read Z * (read (D 0 (D 1 S)) + read (D 0 S) * read (D 1 S)) := by
    simpa only [map_mul, map_add, referenceUV_restrictedSourceDerivative, read, D, S] using
      congrArg (PowerSeries.map R.toRingHom) (referenceUV_couplingRestriction_twoSourceProduct Z hZ 0 1)
  have hfinite (U : PowerSeries (Alg (irDim (packet7InitialRadius G) L)))
      (hU : ∀ n ≥ K, PowerSeries.coeff n U = 0) : Summable fun n => ‖PowerSeries.coeff n U‖ :=
    (hasSum_sum_of_ne_finset_zero (s := Finset.range K) fun n hn =>
      norm_eq_zero.mpr (hU n (not_lt.mp (Finset.mem_range.not.mp hn)))).summable
  have h₁ (i : Fin 2) : Summable fun n => ‖PowerSeries.coeff n (read (D i S))‖ := by
    rw [show read (D i S) = Q * read (D i Z) by rw [hproduct i, ← mul_assoc, hQ, one_mul]]
    exact (tsum_coeff_mul_of_norm_summable _ _ hnQ (hfinite _ (fun n hn => (hp n hn).2.1 i))).1
  refine ⟨h₁, ?_⟩
  have hsub : read (D 0 (D 1 S)) =
      Q * read (D 0 (D 1 Z)) - read (D 0 S) * read (D 1 S) := by
    rw [hmix, ← mul_assoc, hQ, one_mul, add_sub_cancel_right]
  have hA := (tsum_coeff_mul_of_norm_summable Q _ hnQ (hfinite _ (fun n hn => (hp n hn).2.2))).1
  have hB := (tsum_coeff_mul_of_norm_summable _ _ (h₁ 0) (h₁ 1)).1
  rw [hsub]
  simp only [map_sub]
  exact (hA.add hB).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_sub_le _ _

end TiltedIsing.Impl.Reference
