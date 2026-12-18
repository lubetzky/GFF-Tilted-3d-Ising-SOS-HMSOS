-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardOneDensity
import TiltedIsing.Impl.RG.ReferenceLatticeWardSourceNormalization
import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalShift
import TiltedIsing.Impl.RG.SharpTwoEdgeWardFreeEnergy
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianWidth
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! # Finite carrier Ward pressure
The vacuum derivative inserts the unit interaction. Expanding the interaction
expresses the derivative as a finite sum of mixed two-density moments.
-/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- The vacuum power series for the physical Ward parameters on the finite carrier. -/
@[expose] noncomputable def referenceLatticeCarrierWardVacuumSeries
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (v : ℤ × ℤ → ℂ) : PowerSeries ℂ :=
  referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v (fun _ => ∅) ∅

/-- The finite vacuum derivative is the weighted mixed moment series. The volume is
the carrier volume and the prefactor is the square of the wavefunction parameter. -/
theorem referenceLatticeCarrierWardVacuumSeries_derivative
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (v : ℤ × ℤ → ℂ) :
    d⁄dX (referenceLatticeCarrierWardVacuumSeries P D vol hvol v) =
      C ((P.wavefunction.val : ℂ) ^ 2 * D.volume) *
        ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
          C (v p) * referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v
            (referenceLatticeWardTransferSources (-p) false) Finset.univ := by
  let E := gaussianExpectationLinearMap
    (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
    (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
  let I := referenceLatticeCarrierInteraction D 1 v
  let Y := fun p => referenceLatticeCarrierDensityFourier D true p *
    referenceLatticeCarrierDensityFourier D false (-p)
  have hvac (n : ℕ) :
      coeff n (referenceLatticeCarrierWardVacuumSeries P D vol hvol v) =
        (n.factorial : ℂ)⁻¹ * (((P.wavefunction.val : ℂ) ^ 2) ^ n * E (I ^ n)) := by
    simp only [referenceLatticeCarrierWardVacuumSeries, referenceLatticeCarrierWardTwoSourceSeries,
      LinkedCluster.momentSeries, coeff_mk, twoSourceEvenMoment, Finset.prod_empty, one_mul,
      Subalgebra.coe_pow]
    rfl
  have hsrc (p : ℤ × ℤ) (n : ℕ) :
      coeff n (referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v
        (referenceLatticeWardTransferSources (-p) false) Finset.univ) =
        (n.factorial : ℂ)⁻¹ * (((P.wavefunction.val : ℂ) ^ 2) ^ n * E (Y p * I ^ n)) := by
    simp only [referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
      coeff_mk, twoSourceEvenMoment, Fin.prod_univ_two, Subalgebra.coe_mul, Subalgebra.coe_pow]
    change _ * (_ * E ((referenceLatticeCarrierSourceInsertion D
      (referenceLatticeWardTransferSources (-p) false 0) *
      referenceLatticeCarrierSourceInsertion D
        (referenceLatticeWardTransferSources (-p) false 1)) * I ^ n)) = _
    have h0 : referenceLatticeWardTransferSources (-p) false 0 = {⟨true, -(-p), 1⟩} := rfl
    have h1 : referenceLatticeWardTransferSources (-p) false 1 = {⟨false, -p, 1⟩} := rfl
    rw [h0, h1]
    simp only [referenceLatticeCarrierSourceInsertion, Finset.sum_singleton, one_smul,
      neg_neg, Y]
  have hI (n : ℕ) : E (I ^ (n + 1)) =
      ∑ p ∈ referenceLatticeCarrierDifferenceSet D, (D.volume * v p) * E (Y p * I ^ n) := by
    rw [pow_succ']
    nth_rw 1 [show I = ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
      (D.volume * v p) • Y p by simp [I, Y, referenceLatticeCarrierInteraction]]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  ext n
  rw [coeff_derivative, hvac, hI, coeff_C_mul, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [coeff_C_mul, hsrc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

/-- The volume-normalized coefficient of the connected mixed density transfer. -/
@[expose] noncomputable def referenceLatticeWardTransferCoefficient
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (k : ℤ × ℤ) (ω : Bool) (r : ℕ) : ℂ :=
  let D := referenceLatticeDatum χ B hB N
  let vol := referenceLatticeVolume B
  let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
  let w := referenceLatticeCarrierWardTwoSourceSeries P D vol
    (referenceLatticeVolume_pos B hB).ne' v (referenceLatticeWardTransferSources k ω)
  D.volume * coeff r (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2)

/-- For any even Fourier sample, the finite mixed connected series is the two-density
moment series divided by the vacuum series. -/
theorem referenceLatticeCarrierWardMixedConnected_eq_mul_inv_of_even
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (vol : ℝ) (hvol : vol ≠ 0) (v : ℤ × ℤ → ℂ) (hv : ∀ p, v (-p) = v p)
    (k : ℤ × ℤ) (ω : Bool) :
    let D := referenceLatticeDatum χ B hB N
    let w := referenceLatticeCarrierWardTwoSourceSeries P D vol hvol v
      (referenceLatticeWardTransferSources k ω)
    w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2 =
      w Finset.univ * (referenceLatticeCarrierWardVacuumSeries P D vol hvol v)⁻¹ := by
  intro D w
  have hel : w {0} = 0 :=
    referenceLatticeWardTwoSourceSeries_singleton_eq_zero_of_even P χ B hB N vol hvol v hv
      (referenceLatticeWardTransferSources k ω) 0 (!ω) (-k)
      (by simp [referenceLatticeWardTransferSources])
  have hvac : w ∅ = referenceLatticeCarrierWardVacuumSeries P D vol hvol v :=
    referenceLatticeCarrierWardTwoSourceSeries_empty P D vol hvol v _ _
  rw [hel, hvac, zero_mul, zero_mul, sub_zero]

/-- The logarithmic pressure derivative is the potential-weighted sum of connected
transfer coefficients, including the zero transfer.

Statement (At every finite cutoff on an invertible
period lattice, the physical Ward vacuum is the empty-source moment series. The
pressure identity sums over the actual retained difference set, uses the physical
Fourier sample and the factor `Z²`, and includes the mixed transfer `(-p, false)`.
The Gaussian assumption is the potential selected. -/
theorem referenceLatticeWardLogPartition_coeff_succ_of_gaussianWidth
    (P : GMT20WardTorusParameters) {ρ : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P ρ)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N n : ℕ) :
    let D := referenceLatticeDatum χ B hB N
    let vol := referenceLatticeVolume B
    let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let W := referenceLatticeCarrierWardVacuumSeries P D vol
      (referenceLatticeVolume_pos B hB).ne' v
    coeff (n + 1) (logOf W) * ((n : ℂ) + 1) =
      (P.wavefunction.val : ℂ) ^ 2 *
        ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
          v p * referenceLatticeWardTransferCoefficient P χ B hB N (-p) false n := by
  intro D vol v W
  let hvol := (referenceLatticeVolume_pos B hB).ne'
  have h0 : constantCoeff W = 1 :=
    referenceLatticeCarrierWardTwoSourceSeries_constantCoeff_empty P D vol hvol v _
  have hlog : d⁄dX (logOf W) = d⁄dX W * W⁻¹ := by
    rw [← PowerSeriesEval.derivative_logOf_mul W h0, mul_assoc,
      PowerSeries.mul_inv_cancel _ (by rw [h0]; exact one_ne_zero), mul_one]
  have hv (p : ℤ × ℤ) : v (-p) = v p := by
    dsimp only [v]
    rw [referenceLatticeWardPeriodicMomentum_neg, hP.even]
  rw [← coeff_derivative, hlog,
    show d⁄dX W = _ from referenceLatticeCarrierWardVacuumSeries_derivative P D vol hvol v,
    mul_assoc, coeff_C_mul, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc (C (v p)), coeff_C_mul]
  have ht := referenceLatticeCarrierWardMixedConnected_eq_mul_inv_of_even P χ B hB N vol hvol v hv
    (-p) false
  dsimp only at ht
  change _ = _ * (v p * (D.volume * coeff n _))
  rw [ht]
  ring

/-- The pressure identity for the unit-width potential. -/
theorem referenceLatticeWardLogPartition_coeff_succ
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N n : ℕ) :
    let D := referenceLatticeDatum χ B hB N
    let vol := referenceLatticeVolume B
    let v := fun p => P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let W := referenceLatticeCarrierWardVacuumSeries P D vol
      (referenceLatticeVolume_pos B hB).ne' v
    coeff (n + 1) (logOf W) * ((n : ℂ) + 1) =
      (P.wavefunction.val : ℂ) ^ 2 *
        ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
          v p * referenceLatticeWardTransferCoefficient P χ B hB N (-p) false n := by
  exact referenceLatticeWardLogPartition_coeff_succ_of_gaussianWidth P
    (referenceLatticeWardHasGaussianWidth_one P hP) χ B hB N n

end TiltedIsing.Impl.RG
