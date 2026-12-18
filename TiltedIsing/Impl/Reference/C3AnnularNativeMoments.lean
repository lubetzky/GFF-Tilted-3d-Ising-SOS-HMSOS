-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularNativeLog
import all TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import all TiltedIsing.Impl.Reference.C3AnnularNativeLog
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Tactic

/-! # Exact evaluation of the four native marked moments -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- Read the native even Fourier coefficients back in the retained
two-block field algebra at the scale-zero cutoff. -/
@[expose] noncomputable def packet7C3UVMarkedReadout (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :
    Algebra.even (irDim (gmt20NativeUVRadius N) L) →ₐ[ℂ] Alg (irDim (packet7InitialRadius G) L) :=
  (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).comp
    (phiEmbed.comp (Algebra.even _).val)

/-- The formal finite partition has unit constant term, before either
source or coupling is evaluated. -/
theorem packet7C3UVMarkedPartition_constant (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    (packet7C3UVMarkedPartition G g L N w x).constantCoeff = 1 := by
  unfold packet7C3UVMarkedPartition
  apply exponentialPartition_constant
  exact evenExpectation_one _ _ _

/-- Every projected formal partition coefficient is the Wick integral
of the native insertion powers, with the three independent factorials. -/
theorem packet7C3UVMarkedPartition_coeff (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) (r p q : ℕ) :
    let Z := packet7C3UVMarkedPartition G g L N w x
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q
    let U := packet7C3UVMarkedInsertions G g L N w x
    let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) L N
    let E := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).toLinearMap.comp
      ((partialWick C).comp substitute.toLinearMap)
    packet7C3UVMarkedReadout G L N (coeff a Z) =
      E ((((r.factorial : ℂ)⁻¹) • U none ^ r) *
        (((p.factorial : ℂ)⁻¹) • U (some 0) ^ p) *
        (((q.factorial : ℂ)⁻¹) • U (some 1) ^ q)) := by
  intro Z a U C E
  let X := packet7C3UVMarkedEvenInsertions G g L N w x
  let A i := (((a i).factorial : ℂ)⁻¹) • X i ^ a i
  have hz : (coeff a Z).val = externalCovarianceFunctional (Matrix.diagonal C)
      (packet7C3UVMarkedSplit _ (∏ i, A i)) := rfl
  have hn : a none = r := by simp [a, Finsupp.single_apply]
  have h0 : a (some 0) = p := by simp [a, Finsupp.single_apply]
  have h1 : a (some 1) = q := by simp [a, Finsupp.single_apply]
  change gmt20NativeRestrictModes _ _ L (phiEmbed (coeff a Z).val) = _
  rw [hz, Fintype.prod_option, Fin.prod_univ_two]
  simp only [A, hn, h0, h1, map_mul, map_smul, map_pow, X, U, markedSplit_evenInsertions]
  dsimp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_smul, map_pow]
  rw [mul_assoc]

noncomputable local instance momentFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance momentNormedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

private theorem sum_nativeMoment {m n : ℕ} (E : Alg m →ₗ[ℂ] Alg n) (V A B : Alg m)
    (hV : scalarPart V = 0) :
    let f r := E ((((r.factorial : ℂ)⁻¹) • V ^ r) * A * B)
    (Summable fun r => ‖f r‖) ∧ HasSum f (E (expTrunc V * A * B)) := by
  intro f
  let b := Finset.range (4*m+2)
  have hz (r : ℕ) (hr : r ∉ b) : f r = 0 := by
    have hr' : 4*m+1 ≤ r := by
      dsimp only [b] at hr
      simp only [Finset.mem_range, not_lt] at hr
      omega
    simp only [f, pow_eq_zero_of_scalarPart_eq_zero_of_le hV hr', smul_zero, zero_mul, map_zero]
  have hs : HasSum f (∑ r ∈ b, f r) := hasSum_sum_of_ne_finset_zero hz
  have hn : (∑ r ∈ b, f r) = E (expTrunc V * A * B) := by
    unfold expTrunc
    simp only [Finset.sum_mul, map_sum, f, b]
  have hnorm : HasSum (fun r => ‖f r‖) (∑ r ∈ b, ‖f r‖) :=
    hasSum_sum_of_ne_finset_zero (fun r hr => by
      rw [hz r hr]
      exact norm_zero)
  exact ⟨hnorm.summable, hn ▸ hs⟩

/-- Evaluation at the supplied bare coupling, included in the
interaction insertion, gives the four literal unnormalized moments of
the same retained native weight. The evaluated series terminate because
the bare interaction has zero augmentation on the finite carrier. -/
theorem packet7C3UVMarkedPartition_eval (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    let Z := packet7C3UVMarkedPartition G g L N w x
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let W := packet7C3UVMarkedWeight G g L N w x
    let f T r := PowerSeries.coeff r (read T)
    (Summable fun r => ‖f Z r‖) ∧
    HasSum (f Z) W.ordinary ∧ HasSum (f (D 0 Z)) W.left ∧ HasSum (f (D 1 Z)) W.right ∧
    HasSum (f (D 0 (D 1 Z))) W.mixed := by
  intro Z R read D W f
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let U := packet7C3UVMarkedInsertions G g L N w x
  let V := substitute (U none)
  let A := substitute (U (some 0))
  let B := substitute (U (some 1))
  let E := (gmt20NativeRestrictModes b c L).toLinearMap.comp (partialWick C)
  have hV : scalarPart V = 0 := scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N
  have h (r p q : ℕ) :
      R (coeff (Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q) Z) =
        E ((((r.factorial : ℂ)⁻¹) • V ^ r) *
          (((p.factorial : ℂ)⁻¹) • A ^ p) * (((q.factorial : ℂ)⁻¹) • B ^ q)) := by
    rw [packet7C3UVMarkedPartition_coeff]
    simp only [P, b, c, C, E, U, V, A, B, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_mul, map_pow, map_smul]
  have h₀ (r : ℕ) : f Z r = E ((((r.factorial : ℂ)⁻¹) • V^r) * 1 * 1) := by
    simp only [f, read, PowerSeries.coeff_map, referenceUV_coeff_couplingRestriction,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul] using h r 0 0
  have h₁ (r : ℕ) : f (D 0 Z) r = E ((((r.factorial : ℂ)⁻¹) • V^r) * A * 1) := by
    simp only [f, read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change R (PowerSeries.coeff r (referenceUV_restrictedSourceDerivative 0 Z)) = _
    rw [referenceUV_coeff_restrictedSourceDerivative]
    simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      inv_one, pow_zero, pow_one, one_smul] using h r 1 0
  have h₂ (r : ℕ) : f (D 1 Z) r = E ((((r.factorial : ℂ)⁻¹) • V^r) * 1 * B) := by
    simp only [f, read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change R (PowerSeries.coeff r (referenceUV_restrictedSourceDerivative 1 Z)) = _
    rw [referenceUV_coeff_restrictedSourceDerivative]
    simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      inv_one, pow_zero, pow_one, one_smul] using h r 0 1
  have h₁₂ (r : ℕ) : f (D 0 (D 1 Z)) r = E ((((r.factorial : ℂ)⁻¹) • V^r) * A * B) := by
    simp only [f, read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [referenceUV_coeff_restrictedTwoSourceDerivative Z (by decide : (0 : Fin 2) ≠ 1)]
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul] using h r 1 1
  have hW₀ : W.ordinary = E (expTrunc V) := rfl
  have hW₁ : W.left = E (expTrunc V * A) := rfl
  have hW₂ : W.right = E (expTrunc V * B) := rfl
  have hW₁₂ : W.mixed = E (expTrunc V * A * B) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [funext h₀]
    exact (sum_nativeMoment E V 1 1 hV).1
  · rw [funext h₀, hW₀]
    simpa only [mul_one] using (sum_nativeMoment E V 1 1 hV).2
  · rw [funext h₁, hW₁]
    simpa only [mul_one] using (sum_nativeMoment E V A 1 hV).2
  · rw [funext h₂, hW₂]
    simpa only [mul_one] using (sum_nativeMoment E V 1 B hV).2
  · rw [funext h₁₂, hW₁₂]
    exact (sum_nativeMoment E V A B hV).2

end TiltedIsing.Impl.Reference
