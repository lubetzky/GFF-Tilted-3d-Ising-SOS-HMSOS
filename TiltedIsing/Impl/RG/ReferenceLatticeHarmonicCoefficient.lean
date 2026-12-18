-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicFullDeterminant
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicInteraction
public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicSeries
import Mathlib.Tactic

/-! # Coefficients of the two-source Gaussian determinant -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A finite two-variable power expansion has the product coefficients when it
agrees everywhere with a product of univariate polynomials. -/
theorem referenceLattice_doubleSum_coeff (K : ℕ) (c : ℕ → ℕ → ℂ)
    (p q : Polynomial ℂ)
    (h : ∀ x y : ℂ, (∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      c m n * x ^ m * y ^ n) = p.eval x * q.eval y)
    (m n : ℕ) (hm : m < K) (hn : n < K) :
    c m n = p.coeff m * q.coeff n := by
  have hx (y : ℂ) :
      (∑ i ∈ Finset.range K, Polynomial.monomial i
        (∑ j ∈ Finset.range K, c i j * y ^ j)) = p * Polynomial.C (q.eval y) := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul,
      mul_assoc, mul_comm, mul_left_comm] using h x y
  have hy (y : ℂ) : (∑ j ∈ Finset.range K, c m j * y ^ j) = p.coeff m * q.eval y := by
    have hc := congrArg (fun f : Polynomial ℂ => f.coeff m) (hx y)
    simpa [Polynomial.coeff_sum, Polynomial.coeff_monomial, Finset.mem_range, hm,
      Polynomial.coeff_mul_C] using hc
  have hp : (∑ j ∈ Finset.range K, Polynomial.monomial j (c m j)) =
      Polynomial.C (p.coeff m) * q := by
    apply Polynomial.funext
    intro y
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using hy y
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff n) hp
  simpa [Polynomial.coeff_sum, Polynomial.coeff_monomial, Finset.mem_range, hn,
    Polynomial.coeff_C_mul] using hc

/-- Each mixed zero-density moment is the corresponding product of chiral
constant-source coefficients, with its explicit factorial and volume factors. -/
theorem referenceLatticeFullConstantSource_density_moment_coeff
    (D : ReferenceLatticeCarrierDatum) (m n : ℕ)
    (hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1)
    (hn : n < Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1) :
    ((m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹) *
      (-D.volume) ^ m * (-D.volume) ^ n *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (referenceLatticeCarrierDensityFourier D true 0 ^ m *
          referenceLatticeCarrierDensityFourier D false 0 ^ n) =
    (referenceLatticeConstantSourcePolynomial D true).coeff m *
      (referenceLatticeConstantSourcePolynomial D false).coeff n := by
  apply referenceLattice_doubleSum_coeff _ _ _ _ _ m n hm hn
  intro x y
  have h := referenceLatticeFullConstantSource_density_moments D (fun b => if b then x else y)
  have hf : (false = true) = False := propext (by decide)
  simp only [if_true, hf, if_false] at h
  rw [← referenceLatticeCarrierChiralPartition_constantSource,
    ← referenceLatticeConstantSourcePolynomial_eval,
    ← referenceLatticeCarrierChiralPartition_constantSource,
    ← referenceLatticeConstantSourcePolynomial_eval] at h
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    apply Finset.sum_congr rfl <;> intro j hj <;> ring

/-- The diagonal density moment carries the factorial pairing of the two
chiral determinant coefficients. -/
theorem referenceLatticeFullConstantSource_diagonal_moment
    (D : ReferenceLatticeCarrierDatum) (m : ℕ)
    (hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1) :
    (m.factorial : ℂ)⁻¹ * D.volume ^ (2 * m) *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (referenceLatticeCarrierDensityFourier D true 0 ^ m *
          referenceLatticeCarrierDensityFourier D false 0 ^ m) =
    (m.factorial : ℂ) * (referenceLatticeConstantSourcePolynomial D true).coeff m *
      (referenceLatticeConstantSourcePolynomial D false).coeff m := by
  have h := referenceLatticeFullConstantSource_density_moment_coeff D m m hm hm
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hp : (-D.volume) ^ m * (-D.volume) ^ m = D.volume ^ (2 * m) := by
    rw [← mul_pow, neg_mul_neg, ← pow_two, ← pow_mul]
  calc
    _ = (m.factorial : ℂ) * (((m.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (-D.volume) ^ m * (-D.volume) ^ m *
        gaussianExpectation (referenceLatticeCarrierFullKernel D)
          (referenceLatticeCarrierFullKernelDet_ne_zero D)
          (referenceLatticeCarrierDensityFourier D true 0 ^ m *
            referenceLatticeCarrierDensityFourier D false 0 ^ m)) := by
      rw [← hp]
      field_simp
      <;> ring
    _ = _ := by rw [h]; ring

/-- The normalized Gaussian moment of the harmonic interaction is the
corresponding coefficient of the factorial-paired determinant series. -/
theorem referenceLatticeHarmonicInteraction_moment_coeff
    (D : ReferenceLatticeCarrierDatum)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) (m : ℕ)
    (hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1) :
    (m.factorial : ℂ)⁻¹ * gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) =
    PowerSeries.coeff m (referenceLatticeHarmonicSeries D D.volume) := by
  have hc : Commute (referenceLatticeCarrierDensityFourier D true 0)
      (referenceLatticeCarrierDensityFourier D false 0) := by
    exact bilinearForm_commute _ _
  rw [referenceLatticeCarrierInteraction_harmonic D 1 h0, one_mul,
    smul_pow, hc.mul_pow, ← gaussianExpectationLinearMap_apply, map_smul, smul_eq_mul,
    referenceLatticeHarmonicSeries_coeff]
  simp only [gaussianExpectationLinearMap_apply]
  have h := referenceLatticeFullConstantSource_diagonal_moment D m hm
  have hv : D.volume ^ m ≠ 0 := pow_ne_zero _ D.volume_ne_zero
  have hp : D.volume ^ (2 * m) = D.volume ^ m * D.volume ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp] at h
  apply (eq_div_iff hv).2
  calc
    _ = (m.factorial : ℂ)⁻¹ * (D.volume ^ m * D.volume ^ m) *
        gaussianExpectation (referenceLatticeCarrierFullKernel D)
          (referenceLatticeCarrierFullKernelDet_ne_zero D)
          (referenceLatticeCarrierDensityFourier D true 0 ^ m *
            referenceLatticeCarrierDensityFourier D false 0 ^ m) := by ring
    _ = _ := h

/-- A coefficient beyond the truncation of a two-variable expansion vanishes
when the second factor has constant coefficient one. -/
theorem referenceLattice_doubleSum_coeff_eq_zero (K : ℕ) (c : ℕ → ℕ → ℂ)
    (p q : Polynomial ℂ)
    (h : ∀ x y : ℂ, (∑ m ∈ Finset.range K, ∑ n ∈ Finset.range K,
      c m n * x ^ m * y ^ n) = p.eval x * q.eval y)
    (hq : q.eval 0 = 1) (m : ℕ) (hm : K ≤ m) : p.coeff m = 0 := by
  have hp : (∑ i ∈ Finset.range K, Polynomial.monomial i
        (∑ j ∈ Finset.range K, c i j * (0 : ℂ) ^ j)) = p := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul,
      mul_assoc, mul_comm, mul_left_comm, hq] using h x 0
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff m) hp
  simpa [Polynomial.coeff_sum, Polynomial.coeff_monomial, Finset.mem_range,
    Nat.not_lt.mpr hm] using hc.symm

/-- A finite constant-source polynomial has no coefficients above the full
carrier field dimension. -/
theorem referenceLatticeConstantSourcePolynomial_coeff_eq_zero_of_card_lt
    (D : ReferenceLatticeCarrierDatum) (m : ℕ)
    (hm : Fintype.card (ReferenceLatticeCarrierFieldMode D) < m) :
    (referenceLatticeConstantSourcePolynomial D true).coeff m = 0 := by
  let c : ℕ → ℕ → ℂ := fun i j =>
    ((i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) *
      (-D.volume) ^ i * (-D.volume) ^ j *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (referenceLatticeCarrierDensityFourier D true 0 ^ i *
          referenceLatticeCarrierDensityFourier D false 0 ^ j)
  apply referenceLattice_doubleSum_coeff_eq_zero
    (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1) c
    (referenceLatticeConstantSourcePolynomial D true)
    (referenceLatticeConstantSourcePolynomial D false) ?_ ?_ m (by omega)
  · intro x y
    have h := referenceLatticeFullConstantSource_density_moments D (fun b => if b then x else y)
    have hf : (false = true) = False := propext (by decide)
    simp only [if_true, hf, if_false] at h
    rw [← referenceLatticeCarrierChiralPartition_constantSource,
      ← referenceLatticeConstantSourcePolynomial_eval,
      ← referenceLatticeCarrierChiralPartition_constantSource,
      ← referenceLatticeConstantSourcePolynomial_eval] at h
    convert h using 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> dsimp [c] <;> ring
  · rw [← Polynomial.coeff_zero_eq_eval_zero, referenceLatticeConstantSourcePolynomial_coeff_zero]

/-- The harmonic moment identity holds at every order, including orders past
nilpotence of the finite carrier. -/
theorem referenceLatticeHarmonicInteraction_moment_coeff_all
    (D : ReferenceLatticeCarrierDatum)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) =
    PowerSeries.coeff m (referenceLatticeHarmonicSeries D D.volume) := by
  by_cases hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1
  · exact referenceLatticeHarmonicInteraction_moment_coeff D h0 m hm
  · have hz : referenceLatticeCarrierDensityFourier D true 0 ^ m = 0 := by
      rw [referenceLatticeCarrierDensityFourier]
      exact pow_eq_zero_of_le (by omega) (bilinearForm_pow_eq_zero _)
    have hc : Commute (referenceLatticeCarrierDensityFourier D true 0)
        (referenceLatticeCarrierDensityFourier D false 0) := bilinearForm_commute _ _
    rw [referenceLatticeCarrierInteraction_harmonic D 1 h0, one_mul,
      smul_pow, hc.mul_pow, hz]
    simp [referenceLatticeHarmonicSeries_coeff,
      referenceLatticeConstantSourcePolynomial_coeff_eq_zero_of_card_lt D m (by omega),
      ← gaussianExpectationLinearMap_apply]

/-- The Gaussian interaction moments assembled as a formal coupling series. -/
@[expose] noncomputable def referenceLatticeHarmonicGaussianSeries
    (D : ReferenceLatticeCarrierDatum) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (m.factorial : ℂ)⁻¹ *
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m)

/-- The full finite Gaussian coupling series equals the factorial pairing of the
constant-source chiral determinants. -/
theorem referenceLatticeHarmonicGaussianSeries_eq
    (D : ReferenceLatticeCarrierDatum)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) :
    referenceLatticeHarmonicGaussianSeries D = referenceLatticeHarmonicSeries D D.volume := by
  ext m
  simpa [referenceLatticeHarmonicGaussianSeries] using
    referenceLatticeHarmonicInteraction_moment_coeff_all D h0 m

/-- At fixed volume, convergence of the chiral determinant coefficients gives
coefficientwise convergence of the logarithmic derivative of the finite
Gaussian interaction series. -/
theorem referenceLatticeHarmonicGaussianSeries_logDerivative_tendsto_of_chiral
    (D : ℕ → ReferenceLatticeCarrierDatum) (a : Bool → ℕ → ℂ) (Δ : ℂ)
    (h0 : ∀ N, 0 ∈ referenceLatticeCarrierDifferenceSet (D N))
    (hvol : ∀ N, (D N).volume = Δ)
    (h : ∀ ω m, Filter.Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (D N) ω).coeff m) Filter.atTop
      (nhds (a ω m))) (m : ℕ) :
    Filter.Tendsto (fun N => PowerSeries.coeff m
      (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicGaussianSeries (D N)) *
        (referenceLatticeHarmonicGaussianSeries (D N))⁻¹)) Filter.atTop
      (nhds (PowerSeries.coeff m
        (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicLimitSeries a Δ) *
          (referenceLatticeHarmonicLimitSeries a Δ)⁻¹))) := by
  have heq (N : ℕ) : referenceLatticeHarmonicGaussianSeries (D N) =
      referenceLatticeHarmonicSeries (D N) Δ := by
    rw [referenceLatticeHarmonicGaussianSeries_eq (D N) (h0 N), hvol N]
  simpa only [heq] using
    referenceLatticeHarmonicSeries_logDerivative_tendsto_of_chiral D a Δ h m

/-- A harmonic moment with one extra positive-chirality density vanishes:
one of the two chiral determinant coefficients has odd degree. -/
theorem referenceLatticeHarmonic_oneSourceMoment_eq_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N m : ℕ) :
    let D := referenceLatticeDatum χ B hB N
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierDensityFourier D true 0 ^ (m + 1) *
        referenceLatticeCarrierDensityFourier D false 0 ^ m) = 0 := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  change gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierDensityFourier D true 0 ^ (m + 1) *
      referenceLatticeCarrierDensityFourier D false 0 ^ m) = 0
  by_cases hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D)
  · have h := referenceLatticeFullConstantSource_density_moment_coeff D (m + 1) m
      (by omega) (by omega)
    have hz : (referenceLatticeConstantSourcePolynomial D true).coeff (m + 1) *
        (referenceLatticeConstantSourcePolynomial D false).coeff m = 0 := by
      rcases Nat.even_or_odd m with he | ho
      · have ho' : Odd (m + 1) := he.add_odd (by decide)
        rw [referenceLatticeConstantSourcePolynomial_odd_coeff χ B hB N true (m + 1) ho']
        simp
      · rw [referenceLatticeConstantSourcePolynomial_odd_coeff χ B hB N false m ho]
        simp
    rw [hz] at h
    have hs : ((m + 1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ *
        (-D.volume) ^ (m + 1) * (-D.volume) ^ m ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        · exact pow_ne_zero _ (neg_ne_zero.mpr D.volume_ne_zero)
      · exact pow_ne_zero _ (neg_ne_zero.mpr D.volume_ne_zero)
    exact (mul_eq_zero.mp h).resolve_left hs
  · have hz : referenceLatticeCarrierDensityFourier D true 0 ^ (m + 1) = 0 := by
      rw [referenceLatticeCarrierDensityFourier]
      exact pow_eq_zero_of_le (by omega) (bilinearForm_pow_eq_zero _)
    simp [hz, ← gaussianExpectationLinearMap_apply]

/-- The corresponding harmonic moment with one extra negative-chirality
density also vanishes. -/
theorem referenceLatticeHarmonic_otherSourceMoment_eq_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N m : ℕ) :
    let D := referenceLatticeDatum χ B hB N
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierDensityFourier D true 0 ^ m *
        referenceLatticeCarrierDensityFourier D false 0 ^ (m + 1)) = 0 := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  change gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierDensityFourier D true 0 ^ m *
      referenceLatticeCarrierDensityFourier D false 0 ^ (m + 1)) = 0
  by_cases hm : m < Fintype.card (ReferenceLatticeCarrierFieldMode D)
  · have h := referenceLatticeFullConstantSource_density_moment_coeff D m (m + 1)
      (by omega) (by omega)
    have hz : (referenceLatticeConstantSourcePolynomial D true).coeff m *
        (referenceLatticeConstantSourcePolynomial D false).coeff (m + 1) = 0 := by
      rcases Nat.even_or_odd m with he | ho
      · have ho' : Odd (m + 1) := he.add_odd (by decide)
        rw [referenceLatticeConstantSourcePolynomial_odd_coeff χ B hB N false (m + 1) ho']
        simp
      · rw [referenceLatticeConstantSourcePolynomial_odd_coeff χ B hB N true m ho]
        simp
    rw [hz] at h
    have hs : (m.factorial : ℂ)⁻¹ * ((m + 1).factorial : ℂ)⁻¹ *
        (-D.volume) ^ m * (-D.volume) ^ (m + 1) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        · exact pow_ne_zero _ (neg_ne_zero.mpr D.volume_ne_zero)
      · exact pow_ne_zero _ (neg_ne_zero.mpr D.volume_ne_zero)
    exact (mul_eq_zero.mp h).resolve_left hs
  · have hz : referenceLatticeCarrierDensityFourier D false 0 ^ (m + 1) = 0 := by
      rw [referenceLatticeCarrierDensityFourier]
      exact pow_eq_zero_of_le (by omega) (bilinearForm_pow_eq_zero _)
    simp [hz, ← gaussianExpectationLinearMap_apply]

/-- Every Gaussian harmonic interaction moment with a single zero-mode source
vanishes, for either chirality. -/
theorem referenceLatticeHarmonic_singleSourceInteractionMoment_eq_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N m : ℕ) (ω : Bool)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)) :
    let D := referenceLatticeDatum χ B hB N
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierDensityFourier D ω 0 *
        referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) = 0 := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  let X := referenceLatticeCarrierDensityFourier D true 0
  let Y := referenceLatticeCarrierDensityFourier D false 0
  have hc : Commute X Y := bilinearForm_commute _ _
  change gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (referenceLatticeCarrierDensityFourier D ω 0 *
      referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m) = 0
  rw [referenceLatticeCarrierInteraction_harmonic D 1 h0, one_mul, smul_pow,
    hc.mul_pow, mul_smul_comm, ← gaussianExpectationLinearMap_apply, map_smul]
  cases ω with
  | false =>
    have heq : Y * (X ^ m * Y ^ m) = X ^ m * Y ^ (m + 1) := by
      rw [← mul_assoc, (hc.pow_left m).eq.symm, mul_assoc, pow_succ']
    change D.volume ^ m • gaussianExpectationLinearMap _ _ (Y * (X ^ m * Y ^ m)) = 0
    rw [heq, gaussianExpectationLinearMap_apply,
      referenceLatticeHarmonic_otherSourceMoment_eq_zero χ B hB N m]
    simp
  | true =>
    have heq : X * (X ^ m * Y ^ m) = X ^ (m + 1) * Y ^ m := by
      rw [← mul_assoc, pow_succ']
    change D.volume ^ m • gaussianExpectationLinearMap _ _ (X * (X ^ m * Y ^ m)) = 0
    rw [heq, gaussianExpectationLinearMap_apply,
      referenceLatticeHarmonic_oneSourceMoment_eq_zero χ B hB N m]
    simp

/-- Differentiating the harmonic coupling series inserts both zero-mode
densities, with the interaction's volume factor. -/
theorem referenceLatticeHarmonicGaussianSeries_derivative_coeff
    (D : ReferenceLatticeCarrierDatum)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicGaussianSeries D)) =
    D.volume * ((m.factorial : ℂ)⁻¹ *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (referenceLatticeCarrierDensityFourier D true 0 *
          referenceLatticeCarrierDensityFourier D false 0 *
          referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m)) := by
  let I := referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample
  let X := referenceLatticeCarrierDensityFourier D true 0 *
    referenceLatticeCarrierDensityFourier D false 0
  have hi : I = D.volume • X := by
    simpa [I, X] using referenceLatticeCarrierInteraction_harmonic D 1 h0
  have he : gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D) (I ^ (m + 1)) =
      D.volume * gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D) (X * I ^ m) := by
    rw [pow_succ', hi, smul_mul_assoc, ← gaussianExpectationLinearMap_apply, map_smul]
    simp only [gaussianExpectationLinearMap_apply, smul_eq_mul]
  rw [PowerSeries.coeff_derivative]
  simp only [referenceLatticeHarmonicGaussianSeries, PowerSeries.coeff_mk]
  change ((m + 1).factorial : ℂ)⁻¹ *
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D) (I ^ (m + 1)) *
        (m + 1 : ℂ) = _
  rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  have hn : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  <;> ring

/-- The coupling series of Gaussian moments with both zero-mode sources. -/
@[expose] noncomputable def referenceLatticeHarmonicMixedMomentSeries
    (D : ReferenceLatticeCarrierDatum) : PowerSeries ℂ :=
  PowerSeries.mk fun m => (m.factorial : ℂ)⁻¹ *
    gaussianExpectation (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (referenceLatticeCarrierDensityFourier D true 0 *
        referenceLatticeCarrierDensityFourier D false 0 *
        referenceLatticeCarrierInteraction D 1 referenceLatticeHarmonicSample ^ m)

/-- The normalized mixed moment series is the coupling logarithmic derivative,
up to the volume factor in the interaction. -/
theorem referenceLatticeHarmonicMixedMomentSeries_normalized
    (D : ReferenceLatticeCarrierDatum)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) :
    PowerSeries.C D.volume * referenceLatticeHarmonicMixedMomentSeries D *
        (referenceLatticeHarmonicGaussianSeries D)⁻¹ =
      PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicGaussianSeries D) *
        (referenceLatticeHarmonicGaussianSeries D)⁻¹ := by
  congr 1
  ext m
  simp only [PowerSeries.coeff_C_mul, referenceLatticeHarmonicMixedMomentSeries,
    PowerSeries.coeff_mk]
  exact (referenceLatticeHarmonicGaussianSeries_derivative_coeff D h0 m).symm

/-- The complete one-source harmonic moment series vanishes for either
chirality on a physical lattice. -/
theorem referenceLatticeHarmonic_singleSourceMomentSeries_eq_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)) :
    (PowerSeries.mk fun m => (m.factorial : ℂ)⁻¹ *
      gaussianExpectation (referenceLatticeCarrierFullKernel (referenceLatticeDatum χ B hB N))
        (referenceLatticeCarrierFullKernelDet_ne_zero (referenceLatticeDatum χ B hB N))
        (referenceLatticeCarrierDensityFourier (referenceLatticeDatum χ B hB N) ω 0 *
          referenceLatticeCarrierInteraction (referenceLatticeDatum χ B hB N) 1
            referenceLatticeHarmonicSample ^ m)) = 0 := by
  ext m
  simp only [PowerSeries.coeff_mk, map_zero]
  rw [referenceLatticeHarmonic_singleSourceInteractionMoment_eq_zero χ B hB N m ω h0]
  simp

end TiltedIsing.Impl.RG
