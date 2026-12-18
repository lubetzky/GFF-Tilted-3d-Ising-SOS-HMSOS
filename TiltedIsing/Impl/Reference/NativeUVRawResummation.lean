-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVRawOrders
public import TiltedIsing.Impl.Reference.C3WardUVAbsolute
public import TiltedIsing.Impl.Reference.C3AnnularNativeMoments
public import TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import all TiltedIsing.Impl.Reference.C3WardSinglePolarization
import all TiltedIsing.Impl.Reference.C3WardUVPartition
import all TiltedIsing.Impl.Reference.C3WardUVAbsolute
import all TiltedIsing.Impl.Reference.C3AnnularNativeMoments
import all TiltedIsing.Impl.Reference.C3AnnularNativeResummation
import all TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import Mathlib.Tactic

/-! # Finite native UV resummation with free density normalization -/

public section

open MvPowerSeries Metric
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters
/-- The native UV weight with tested densities held at their free normalization. -/
@[expose] noncomputable def nativeUVRawWeight
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let b := gmt20NativeUVRadius N
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let ρ₁ := substitute (packet7C3WardTestedDensity G 0 L N ω₁ a₁)
  let ρ₂ := substitute (packet7C3WardTestedDensity G 0 L N ω₂ a₂)
  let integrate := fun A => gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) A)
  ⟨gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N,
    integrate (U * ρ₁), integrate (U * ρ₂), integrate (U * ρ₁ * ρ₂)⟩

@[expose] noncomputable def nativeUVRawInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    Option (Fin 2) → Alg (irDim (gmt20NativeUVRadius N) L)
  | none => gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N
  | some i => packet7C3WardTestedDensity G 0 L N (ω i) (a i)

/-- The tested directions on the commutative even colour carrier. -/
@[expose] noncomputable def nativeUVRawEvenInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    Option (Fin 2) → Algebra.even (irDim (gmt20NativeUVRadius N) L) := fun i =>
  ⟨gmt20NativeUVBareColourMap _ (nativeUVRawInsertions G g L N ω a i), by
    change GrassmannEven (gmt20NativeUVBareColourMap _ (nativeUVRawInsertions G g L N ω a i))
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
    | some j => exact wardTestedDensity_parity G 0 L N (ω j) (a j)⟩

private theorem rawMarkedSplit_evenInsertions (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) (i : Option (Fin 2)) :
    packet7C3UVMarkedSplit _ (nativeUVRawEvenInsertions G g L N ω a i) =
      splitAlg (substitute (nativeUVRawInsertions G g L N ω a i)) := by
  simp only [packet7C3UVMarkedSplit, nativeUVRawEvenInsertions, AlgHom.comp_apply]
  apply congrArg (fun U => splitAlg (substitute U))
  cases i with
  | none => exact packet7C3_restore_uvVertex G g L N
  | some j => exact packet7C3_restore_testedDensity G 0 L N (ω j) (a j)

/-- The finite UV partition before evaluation of its two independent
source variables and its bare coupling activity. -/
@[expose] noncomputable def nativeUVRawPartition (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    MvPowerSeries (Option (Fin 2)) (Algebra.even (irDim (gmt20NativeUVRadius N) L)) :=
  let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N
  referenceUV_exponentialPartition
    (packet7C3EvenExpectation (Matrix.diagonal C) (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _))
    (nativeUVRawEvenInsertions G g L N ω a)

attribute [local instance] momentFinite momentNormedRing

/-- The formal finite partition has unit constant term, before either
source or coupling is evaluated. -/
theorem nativeUVRawPartition_constant (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) :
    (nativeUVRawPartition G g L N ω a₀).constantCoeff = 1 := by
  unfold nativeUVRawPartition
  apply exponentialPartition_constant
  exact evenExpectation_one _ _ _

/-- Every projected formal partition coefficient is the Wick integral
of the native insertion powers, with the three independent factorials. -/
private theorem rawUVPartition_coeff (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) (r p q : ℕ) :
    let Z := nativeUVRawPartition G g L N ω a₀
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q
    let U := nativeUVRawInsertions G g L N ω a₀
    let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) L N
    let E := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).toLinearMap.comp
      ((partialWick C).comp substitute.toLinearMap)
    packet7C3UVMarkedReadout G L N (coeff a Z) =
      E ((((r.factorial : ℂ)⁻¹) • U none ^ r) *
        (((p.factorial : ℂ)⁻¹) • U (some 0) ^ p) *
        (((q.factorial : ℂ)⁻¹) • U (some 1) ^ q)) := by
  intro Z a U C E
  let X := nativeUVRawEvenInsertions G g L N ω a₀
  let A i := (((a i).factorial : ℂ)⁻¹) • X i ^ a i
  have hz : (coeff a Z).val = externalCovarianceFunctional (Matrix.diagonal C)
      (packet7C3UVMarkedSplit _ (∏ i, A i)) := rfl
  have hn : a none = r := by simp [a]
  have h0 : a (some 0) = p := by simp [a]
  have h1 : a (some 1) = q := by simp [a]
  change gmt20NativeRestrictModes _ _ L (phiEmbed (coeff a Z).val) = _
  rw [hz, Fintype.prod_option, Fin.prod_univ_two]
  simp only [A, hn, h0, h1, map_mul, map_smul, map_pow, X, U, rawMarkedSplit_evenInsertions]
  dsimp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_smul, map_pow]
  rw [mul_assoc]

/-- Evaluation at the supplied bare coupling, included in the
interaction insertion, gives the four literal unnormalized moments of
the same retained native weight. The evaluated series terminate because
the bare interaction has zero augmentation on the finite carrier. -/
theorem nativeUVRawPartition_eval (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a₀ : Fin 2 → (ℤ × ℤ) → ℂ) :
    let Z := nativeUVRawPartition G g L N ω a₀
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let W := nativeUVRawWeight G g L N (ω 0) (ω 1) (a₀ 0) (a₀ 1)
    let f T r := PowerSeries.coeff r (read T)
    (Summable fun r => ‖f Z r‖) ∧
    HasSum (f Z) W.ordinary ∧ HasSum (f (D 0 Z)) W.left ∧ HasSum (f (D 1 Z)) W.right ∧
    HasSum (f (D 0 (D 1 Z))) W.mixed := by
  intro Z R read D W f
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let U := nativeUVRawInsertions G g L N ω a₀
  let V := substitute (U none)
  let A := substitute (U (some 0))
  let B := substitute (U (some 1))
  let E := (gmt20NativeRestrictModes b c L).toLinearMap.comp (partialWick C)
  have hV : scalarPart V = 0 := nativeExponent_scalar_zero P packet7C3UVProfile packet7Gaussian g L N
  have h (r p q : ℕ) :
      R (coeff (Finsupp.single none r + Finsupp.single (some 0) p + Finsupp.single (some 1) q) Z) =
        E ((((r.factorial : ℂ)⁻¹) • V ^ r) *
          (((p.factorial : ℂ)⁻¹) • A ^ p) * (((q.factorial : ℂ)⁻¹) • B ^ q)) := by
    rw [rawUVPartition_coeff]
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

/-- Identify the restricted marked coefficient with its signed Gaussian cumulant. -/
theorem nativeUVRawPartition_single_coord
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (i : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) :
    let Z := nativeUVRawPartition G g L N ω a
    let S := referenceUV_formalSourceLog Z
    let R := packet7C3UVMarkedReadout G L N
    (basis _).coord u (R (PowerSeries.coeff r (referenceUV_restrictedSourceDerivative i S))) =
      nativeUVRawOrder G g L N r (fun _ : Fin 1 => ω i) (fun _ => a i) u := by
  intro Z S R
  rw [referenceUV_coeff_restrictedSourceDerivative]
  let e := wardSingleLabel i
  let index : Option (Fin 1) →₀ ℕ := Finsupp.single none r + Finsupp.single (some 0) 1
  have he : Finsupp.embDomain e index = Finsupp.single none r + Finsupp.single (some i) 1 := by
    simp only [index, Finsupp.embDomain_add, Finsupp.embDomain_single]
    rfl
  let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N)
  let F := packet7C3UVMarkedSplit (irDim (gmt20NativeUVRadius N) L)
  let X := nativeUVRawEvenInsertions G g L N ω a
  let E := packet7C3EvenExpectation C F (packet7C3_parityMap_markedSplit _)
  let Z₁ := referenceUV_exponentialPartition E (X ∘ e)
  have hZ : killCompl e Z = Z₁ := restrictWardExponentialPartition e E X
  have hS : killCompl e S = referenceUV_formalSourceLog Z₁ :=
    (referenceUV_formalSourceLog_killCompl e Z
      (nativeUVRawPartition_constant G g L N ω a)).trans (congrArg _ hZ)
  rw [← he, ← coeff_killCompl, hS]
  let Y (j : Fin (r+1)) : Alg (irDim (gmt20NativeUVRadius N) L) := Fin.addCases (fun _ : Fin r =>
    gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)
    (fun _ : Fin 1 => packet7C3WardTestedDensity G 0 L N (ω i) (a i)) j
  have hY (j : Fin (r+1)) :
      F (Fin.addCases (fun _ : Fin r => (X ∘ e) none)
        (fun k : Fin 1 => (X ∘ e) (some k)) j) = splitAlg (substitute (Y j)) := by
    refine Fin.addCases (motive := fun j =>
      F (Fin.addCases (fun _ : Fin r => (X ∘ e) none)
        (fun k : Fin 1 => (X ∘ e) (some k)) j) = splitAlg (substitute (Y j))) ?_ ?_ j
    · intro k
      simp only [F, X, Y, Function.comp_apply, Fin.addCases_left, rawMarkedSplit_evenInsertions,
        nativeUVRawInsertions, show e none = none from rfl]
    · intro k
      simp only [F, X, Y, Function.comp_apply, Fin.addCases_right, rawMarkedSplit_evenInsertions,
        nativeUVRawInsertions, show e (some k) = some i from rfl]
  have h : (coeff index (referenceUV_formalSourceLog Z₁)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun j => splitAlg (substitute (Y j))) := by
    rw [← funext hY]
    exact ward_exponentialPartition_log_oneMark_eq_cumulant C F
      (packet7C3_parityMap_markedSplit _) (X ∘ e) r
  let Q := ((basis _).coord u).comp
    ((gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).comp phiEmbed).toLinearMap
  change Q (coeff index (referenceUV_formalSourceLog Z₁)).val = _
  rw [h, map_smul, smul_eq_mul]
  rfl

attribute [local instance] markedFinite markedNormedRing markedComplete
attribute [local instance] resummationNormedAlgebra resummationAddGroup resummationContinuousSMul

private theorem rawUVPartition_polynomial
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    let Z := nativeUVRawPartition G g L N ω a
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
    rw [rawUVPartition_coeff]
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
    have h := rawUVPartition_coeff G g L N ω a n 0 0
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
of the singleton marked formal logarithms with fixed insertion directions. -/
theorem nativeUVRawPartition_summable_of_vacuum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian (x*g) L N) ≠ 0) :
    let Z := nativeUVRawPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    ∀ i, Summable fun r => ‖PowerSeries.coeff r (read (D i S))‖ := by
  intro Z R read D S
  obtain ⟨hp, hEval⟩ := rawUVPartition_polynomial G g L N ω a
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
  have hZ : Z.constantCoeff = 1 := nativeUVRawPartition_constant G g L N ω a
  have hproduct (i : Fin 2) : read (D i Z) = read Z * read (D i S) := by
    obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
    have h := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hZ) (some i)
    simpa only [hz, referenceUV_couplingRestriction, D, S, read, map_mul] using
      congrArg (PowerSeries.map R.toRingHom) h
  have hfinite (U : PowerSeries (Alg (irDim (packet7InitialRadius G) L)))
      (hU : ∀ n ≥ K, PowerSeries.coeff n U = 0) : Summable fun n => ‖PowerSeries.coeff n U‖ :=
    (hasSum_sum_of_ne_finset_zero (s := Finset.range K) fun n hn =>
      norm_eq_zero.mpr (hU n (not_lt.mp (Finset.mem_range.not.mp hn)))).summable
  have h₁ (i : Fin 2) : Summable fun n => ‖PowerSeries.coeff n (read (D i S))‖ := by
    rw [show read (D i S) = Q * read (D i Z) by rw [hproduct i, ← mul_assoc, hQ, one_mul]]
    exact (tsum_coeff_mul_of_norm_summable _ _ hnQ (hfinite _ (fun n hn => (hp n hn).2.1 i))).1
  exact h₁

/-- On each nonempty coefficient the finite log insertion equals the summed signed orders. -/
theorem nativeUVRawWeight_single_coord_hasSum_of_summable
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hu : u.Nonempty) (i : Fin 2) :
    let Z := nativeUVRawPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let W := nativeUVRawWeight G g L N (ω 0) (ω 1) (a 0) (a 1)
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    scalarPart W.ordinary ≠ 0 →
    (Summable fun r => ‖PowerSeries.coeff r (read (D i S))‖) →
    HasSum (fun r => nativeUVRawOrder G g L N r (fun _ : Fin 1 => ω i) (fun _ => a i) u)
      ((basis _).coord u (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1)) := by
  intro Z R W read D S hW hS
  obtain ⟨hn, hZ₀, hZ₁, hZ₂, _⟩ := nativeUVRawPartition_eval G g L N ω a
  let M := if i = 0 then W.left else W.right
  have hM : HasSum (fun r => PowerSeries.coeff r (read (D i Z))) M := by
    fin_cases i
    · change HasSum (fun r => PowerSeries.coeff r (read (D 0 Z))) W.left
      exact hZ₁
    · change HasSum (fun r => PowerSeries.coeff r (read (D 1 Z))) W.right
      exact hZ₂
  have hC : Z.constantCoeff = 1 := nativeUVRawPartition_constant G g L N ω a
  obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hC ▸ isUnit_one) : IsUnit Z)
  have hproduct : read (D i Z) = read Z * read (D i S) := by
    have h := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hC) (some i)
    simpa only [hz, referenceUV_couplingRestriction, D, S, read, map_mul] using
      congrArg (PowerSeries.map R.toRingHom) h
  have hEval : M = W.ordinary * ∑' r, PowerSeries.coeff r (read (D i S)) := by
    let evaluate (U : PowerSeries (Alg (irDim (packet7InitialRadius G) L))) :=
      ∑' r, PowerSeries.coeff r U
    calc
      M = evaluate (read (D i Z)) := hM.tsum_eq.symm
      _ = evaluate (read Z * read (D i S)) := congrArg evaluate hproduct
      _ = evaluate (read Z) * evaluate (read (D i S)) :=
        (tsum_coeff_mul_of_norm_summable (read Z) (read (D i S)) hn hS).2
      _ = _ := congrArg (· * evaluate (read (D i S))) hZ₀.tsum_eq
  let t := scalarPart W.ordinary
  let I := t⁻¹ • ∑ k ∈ Finset.range (4*(irDim (packet7InitialRadius G) L)+1), (1-t⁻¹ • W.ordinary)^k
  have hI : I * W.ordinary = 1 := left_inverse_markedOrdinary W hW
  have hval : I * M = ∑' r, PowerSeries.coeff r (read (D i S)) := by
    rw [hEval, ← mul_assoc, hI, one_mul]
  let Q := (basis (irDim (packet7InitialRadius G) L)).coord u
  have hcoord : Q (if i = 0 then W.normalizedMarks.1 else W.normalizedMarks.2.1) = Q (I * M) := by
    have h (X : Alg (irDim (packet7InitialRadius G) L)) :
        Q (gmt20NativeLogInsertion W.ordinary X) = Q (I * X) := by
      change Q (I * X - algebraMap ℂ _ (scalarPart (I * X))) = Q (I * X)
      rw [map_sub, show Q (algebraMap ℂ _ (scalarPart (I * X))) = 0 from
        coord_algebraMap_of_nonempty hu _, sub_zero]
    rcases eq_or_ne i 0 with hi | hi
    · simpa only [hi, ite_true, M, Packet7C3MarkedWeight.normalizedMarks] using h W.left
    · simpa only [ite_eq_right hi, M, Packet7C3MarkedWeight.normalizedMarks] using h W.right
  change HasSum _ (Q _)
  rw [hcoord, hval]
  refine (hS.of_norm.hasSum.map Q Q.continuous_of_finiteDimensional).congr_fun ?_
  intro r
  simpa only [Function.comp_apply, Q, read, D, S, R, Z, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    referenceUV_restrictedSourceDerivative] using (nativeUVRawPartition_single_coord G g L N ω a i u r).symm

end TiltedIsing.Impl.Reference
