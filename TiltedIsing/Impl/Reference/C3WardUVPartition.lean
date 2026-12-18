-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardFiniteMoments
public import TiltedIsing.Impl.Reference.C3AnnularNativeMoments
import all TiltedIsing.Impl.Reference.C3AnnularNativeMoments
import all TiltedIsing.Impl.Reference.C3AnnularNativeLog
import all TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import Mathlib.Tactic

/-! # The two tested source variables of the native C.3 UV partition -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem wardTestedDensity_parity (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) :
    parityMap _ (packet7C3WardTestedDensity G g L N ω a) = packet7C3WardTestedDensity G g L N ω a := by
  classical
  unfold packet7C3WardTestedDensity packet7C3WardDensityMode
  simp only [map_smul, map_sum]
  apply congrArg (((L : ℂ)^2 / packet7C3WardInitialDensity G g ω) • ·)
  refine Finset.sum_congr rfl fun k _ => congrArg (a k • ·) ?_
  apply congrArg ((((L : ℂ)^4)⁻¹) • ·)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs
    · rw [map_mul, parityMap_nativePhiMode, parityMap_nativePhiMode, neg_mul_neg]
    · exact map_zero _

/-- The ordinary interaction and the two calibrated tested densities are
the three marked directions of the actual finite Ward UV weight. -/
@[expose] noncomputable def packet7C3WardUVInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    Option (Fin 2) → Alg (irDim (gmt20NativeUVRadius N) L)
  | none => gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
  | some i => packet7C3WardTestedDensity G g L N (ω i) (a i)

/-- The tested directions on the commutative even colour carrier. -/
@[expose] noncomputable def packet7C3WardUVEvenInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    Option (Fin 2) → Algebra.even (irDim (gmt20NativeUVRadius N) L) := fun i =>
  ⟨gmt20NativeUVBareColourMap _ (packet7C3WardUVInsertions G g L N ω a i), by
    change GrassmannEven (gmt20NativeUVBareColourMap _ (packet7C3WardUVInsertions G g L N ω a i))
    rw [grassmannEven_iff_parityMap]
    unfold gmt20NativeUVBareColourMap
    rw [parityMap_exteriorMap_apply]
    congr 1
    cases i with
    | none =>
      let V := gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian
      change parityMap _ (V g L N) = V g L N
      have hg : V g L N = g • V 1 L N := by
        unfold V gmt20NativeUVVertex
        dsimp only
        rw [smul_smul, mul_one_div]
      rw [hg, map_smul]
      exact congrArg (g • ·) (by simpa only [Complex.ofReal_one] using parityMap_nativeVertex G 1 L N)
    | some j => exact wardTestedDensity_parity G g L N (ω j) (a j)⟩

private theorem wardMarkedSplit_evenInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) (i : Option (Fin 2)) :
    packet7C3UVMarkedSplit _ (packet7C3WardUVEvenInsertions G g L N ω a i) =
      splitAlg (substitute (packet7C3WardUVInsertions G g L N ω a i)) := by
  simp only [packet7C3UVMarkedSplit, packet7C3WardUVEvenInsertions, AlgHom.comp_apply]
  apply congrArg (fun U => splitAlg (substitute U))
  cases i with
  | none => exact packet7C3_restore_uvVertex G g L N
  | some j => exact packet7C3_restore_testedDensity G g L N (ω j) (a j)

/-- The finite UV partition before evaluation of its two independent
source variables and its bare coupling activity. -/
@[expose] noncomputable def packet7C3WardUVPartition (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    MvPowerSeries (Option (Fin 2)) (Algebra.even (irDim (gmt20NativeUVRadius N) L)) :=
  let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N
  referenceUV_exponentialPartition
    (packet7C3EvenExpectation (Matrix.diagonal C) (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _))
    (packet7C3WardUVEvenInsertions G g L N ω a)

attribute [local instance] momentFinite momentNormedRing

/-- The formal finite partition has unit constant term, before either
source or coupling is evaluated. -/
theorem packet7C3WardUVPartition_constant (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) :
    (packet7C3WardUVPartition G g L N ω a₀).constantCoeff = 1 := by
  unfold packet7C3WardUVPartition
  apply exponentialPartition_constant
  exact evenExpectation_one _ _ _

/-- Every projected formal partition coefficient is the Wick integral
of the native insertion powers, with the three independent factorials. -/
private theorem wardUVPartition_coeff (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) (r p q : ℕ) :
    let Z := packet7C3WardUVPartition G g L N ω a₀
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q
    let U := packet7C3WardUVInsertions G g L N ω a₀
    let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) L N
    let E := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).toLinearMap.comp
      ((partialWick C).comp substitute.toLinearMap)
    packet7C3UVMarkedReadout G L N (coeff a Z) =
      E ((((r.factorial : ℂ)⁻¹) • U none ^ r) *
        (((p.factorial : ℂ)⁻¹) • U (some 0) ^ p) *
        (((q.factorial : ℂ)⁻¹) • U (some 1) ^ q)) := by
  intro Z a U C E
  let X := packet7C3WardUVEvenInsertions G g L N ω a₀
  let A i := (((a i).factorial : ℂ)⁻¹) • X i ^ a i
  have hz : (coeff a Z).val = externalCovarianceFunctional (Matrix.diagonal C)
      (packet7C3UVMarkedSplit _ (∏ i, A i)) := rfl
  have hn : a none = r := by simp [a, Finsupp.single_apply]
  have h0 : a (some 0) = p := by simp [a, Finsupp.single_apply]
  have h1 : a (some 1) = q := by simp [a, Finsupp.single_apply]
  change gmt20NativeRestrictModes _ _ L (phiEmbed (coeff a Z).val) = _
  rw [hz, Fintype.prod_option, Fin.prod_univ_two]
  simp only [A, hn, h0, h1, map_mul, map_smul, map_pow, X, U, wardMarkedSplit_evenInsertions]
  dsimp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_smul, map_pow]
  rw [mul_assoc]

/-- Evaluation at the supplied bare coupling, included in the
interaction insertion, gives the four literal unnormalized moments of
the same retained native weight. The evaluated series terminate because
the bare interaction has zero augmentation on the finite carrier. -/
theorem packet7C3WardUVPartition_eval (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) :
    let Z := packet7C3WardUVPartition G g L N ω a₀
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let W := packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a₀ 0) (a₀ 1)
    let f T r := PowerSeries.coeff r (read T)
    (Summable fun r => ‖f Z r‖) ∧
    HasSum (f Z) W.ordinary ∧ HasSum (f (D 0 Z)) W.left ∧ HasSum (f (D 1 Z)) W.right ∧
    HasSum (f (D 0 (D 1 Z))) W.mixed := by
  intro Z R read D W f
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let U := packet7C3WardUVInsertions G g L N ω a₀
  let V := substitute (U none)
  let A := substitute (U (some 0))
  let B := substitute (U (some 1))
  let E := (gmt20NativeRestrictModes b c L).toLinearMap.comp (partialWick C)
  have hV : scalarPart V = 0 := nativeExponent_scalar_zero P packet7C3UVProfile packet7Gaussian g L N
  have h (r p q : ℕ) :
      R (coeff (Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q) Z) =
        E ((((r.factorial : ℂ)⁻¹) • V ^ r) *
          (((p.factorial : ℂ)⁻¹) • A ^ p) * (((q.factorial : ℂ)⁻¹) • B ^ q)) := by
    rw [wardUVPartition_coeff]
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
