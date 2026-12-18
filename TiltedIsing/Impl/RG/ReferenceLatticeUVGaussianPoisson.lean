-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianContinuity
public import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson

/-! # Poisson summation from the matrix Gaussian Fourier formula -/

public section

open MeasureTheory
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

/-- Fourier transform of the normalized planar Gaussian. -/
theorem referenceLattice_normalizedGaussian_fourier (w : ReferenceSamplingPlane) :
    𝓕 (fun y : ReferenceSamplingPlane =>
      ((Real.pi⁻¹ * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) w =
      (Real.exp (-(Real.pi ^ 2) * ‖w‖ ^ 2) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := ReferenceSamplingPlane)
    (b := (1 : ℂ)) (by norm_num) w
  have hd : Module.finrank ℝ ReferenceSamplingPlane = 2 := by simp [ReferenceSamplingPlane]
  rw [hd] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, Complex.cpow_one, neg_mul, one_mul] at h
  have hf : (fun y : ReferenceSamplingPlane =>
      ((Real.pi⁻¹ * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) =
      fun y => ((Real.pi⁻¹ : ℝ) : ℂ) * Complex.exp (-(‖y‖ : ℂ) ^ 2) := by
    funext y
    simp
  have hc : 𝓕 (fun y : ReferenceSamplingPlane =>
      ((Real.pi⁻¹ : ℝ) : ℂ) * Complex.exp (-(‖y‖ : ℂ) ^ 2)) w =
      ((Real.pi⁻¹ : ℝ) : ℂ) * 𝓕 (fun y : ReferenceSamplingPlane =>
        Complex.exp (-(‖y‖ : ℂ) ^ 2)) w := by
    simp only [Real.fourier_eq', smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  rw [hf, hc, h]
  norm_num at *

/-- Changing matrix coordinates in the Fourier integral moves the frequency
by the inverse transpose. -/
theorem referenceLatticePulledGaussian_fourier_change
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (n : Fin 2 → ℤ) :
    𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) =
      ((|B.det⁻¹| : ℝ) : ℂ) *
        𝓕 (fun y : ReferenceSamplingPlane =>
          ((Real.pi⁻¹ * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ))
          (WithLp.toLp 2 ![(referenceLatticeMatrixApply (B⁻¹).transpose
            ((n 0 : ℝ), (n 1 : ℝ))).1,
            (referenceLatticeMatrixApply (B⁻¹).transpose
            ((n 0 : ℝ), (n 1 : ℝ))).2]) := by
  let v := referenceLatticeMatrixApply (B⁻¹).transpose ((n 0 : ℝ), (n 1 : ℝ))
  let G : ℝ × ℝ → ℂ := fun q =>
    Complex.exp ((↑(-2 * Real.pi * momentumPairing q v) : ℂ) * Complex.I) *
      ((Real.pi⁻¹ * Real.exp (-(momentumNorm q)^2) : ℝ) : ℂ)
  have hleft : 𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) =
      ∫ q : ℝ × ℝ, G (referenceLatticeMatrixApply B q) := by
    rw [Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding _]
    rw [Measure.volume_eq_prod]
    rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with q
    simp only [referenceLatticePulledGaussian, referenceLatticePoint, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, smul_eq_mul, PiLp.toLp_apply,
      MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.piFinTwo_apply, G]
    congr 3
    have hp := referenceLatticeMatrixApply_dual_pairing B hB ((n 0 : ℝ), (n 1 : ℝ)) (q 0, q 1)
    simp only [v, momentumPairing, mul_comm, add_comm] at hp ⊢
    exact_mod_cast congrArg (fun x : ℝ => Real.pi * (Int.negSucc 1 : ℝ) * x) hp.symm
  have hright : 𝓕 (fun y : ReferenceSamplingPlane =>
      ((Real.pi⁻¹ * Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ))
      (WithLp.toLp 2 ![v.1, v.2]) = ∫ q : ℝ × ℝ, G q := by
    rw [Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding _]
    rw [Measure.volume_eq_prod]
    rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.piFinTwo_apply, G, momentumPairing]
    have hn : ‖WithLp.toLp 2 q‖ ^ 2 = momentumNorm (q 0, q 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      unfold momentumNorm
      rw [Real.sq_sqrt (by positivity)]
    rw [hn]
    congr 3 <;> ring
  rw [hleft, hright, referenceLatticeMatrixApply_integral B hB G]
  simp [Complex.real_smul]

/-- The Fourier samples of the pulled Gaussian are the normalized dual-lattice
Gaussian. -/
theorem referenceLatticePulledGaussian_fourier_samples
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (n : Fin 2 → ℤ) :
    𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) =
      ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B (n 0, n 1) := by
  rw [referenceLatticePulledGaussian_fourier_change B hB n,
    referenceLattice_normalizedGaussian_fourier]
  have hn : ‖WithLp.toLp 2 ![(referenceLatticeMatrixApply (B⁻¹).transpose
      ((n 0 : ℝ), (n 1 : ℝ))).1, (referenceLatticeMatrixApply (B⁻¹).transpose
      ((n 0 : ℝ), (n 1 : ℝ))).2]‖ ^ 2 =
      momentumNorm (referenceLatticeMatrixApply (B⁻¹).transpose
        ((n 0 : ℝ), (n 1 : ℝ))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  rw [hn]
  have hm : momentumNorm (referenceLatticePeriodicMomentum B (n 0, n 1)) ^ 2 =
      (2 * Real.pi) ^ 2 * momentumNorm (referenceLatticeMatrixApply (B⁻¹).transpose
        ((n 0 : ℝ), (n 1 : ℝ))) ^ 2 := by
    simp only [referenceLatticePeriodicMomentum, Prod.fst, Prod.snd]
    unfold momentumNorm
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  simp only [referenceLatticeGaussianSample, hm, Matrix.det_nonsing_inv, abs_inv]
  congr 2
  congr 1
  ring

/-- The explicit Fourier samples imply the summability required by shifted
Poisson summation. -/
theorem referenceLatticePulledGaussian_fourier_summable_of_samples
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (hfourier : ∀ n : Fin 2 → ℤ,
      𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) =
        ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B (n 0, n 1)) :
    Summable (fun n : Fin 2 → ℤ =>
      𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n)) := by
  have hs : Summable (fun p : ℤ × ℤ => referenceLatticeGaussianSample B p) :=
    (referenceLatticeGaussianSample_summable B hB).of_norm
  have hs' : Summable (fun n : Fin 2 → ℤ =>
      referenceLatticeGaussianSample B (n 0, n 1)) := by
    simpa [finTwoArrowEquiv, Function.comp_def] using (finTwoArrowEquiv ℤ).summable_iff.mpr hs
  simpa only [hfourier] using hs'.mul_left ((|B.det|⁻¹ : ℝ) : ℂ)

/-- Shifted Poisson summation for the matrix Gaussian follows from its explicit
Fourier sample formula. -/
theorem referenceLatticePulledGaussian_poisson_of_samples
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (hfourier : ∀ n : Fin 2 → ℤ,
      𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n) =
        ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B (n 0, n 1))
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, referenceLatticePulledGaussian B
      (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        (((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B (n 0, n 1)) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  simpa only [hfourier] using referenceLatticePulledGaussian_poisson_of_summable B hB
    (referenceLatticePulledGaussian_fourier_summable_of_samples B hB hfourier) a

/-- Fourier samples of the pulled Gaussian are summable for every invertible
period matrix. -/
theorem referenceLatticePulledGaussian_fourier_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Summable (fun n : Fin 2 → ℤ =>
      𝓕 (referenceLatticePulledGaussian B) (referenceLatticePoint n)) :=
  referenceLatticePulledGaussian_fourier_summable_of_samples B hB
    (referenceLatticePulledGaussian_fourier_samples B hB)

/-- Shifted Poisson summation for an arbitrary invertible matrix Gaussian. -/
theorem referenceLatticePulledGaussian_poisson
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ, referenceLatticePulledGaussian B
      (WithLp.toLp 2 (a + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      ∑' n : Fin 2 → ℤ,
        (((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B (n 0, n 1)) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) :=
  referenceLatticePulledGaussian_poisson_of_samples B hB
    (referenceLatticePulledGaussian_fourier_samples B hB) a

end TiltedIsing.Impl.RG
