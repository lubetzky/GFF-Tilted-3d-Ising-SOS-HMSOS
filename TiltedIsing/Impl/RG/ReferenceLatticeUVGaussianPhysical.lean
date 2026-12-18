-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPoisson
public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianFourierBound

/-! # Physical coordinates for the Gaussian Poisson formula -/

public section

namespace TiltedIsing.Impl.RG

/-- The Fourier character in lattice coordinates is the physical dual-lattice
phase. -/
theorem referenceLattice_dual_character_physical
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (x : ℝ × ℝ) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (fun i =>
      ((![ (referenceLatticeMatrixApply B⁻¹ x).1,
        (referenceLatticeMatrixApply B⁻¹ x).2 ] i : ℝ) : UnitAddCircle)) =
      Complex.exp (Complex.I * (((referenceLatticePeriodicMomentum B (n 0, n 1)).1 * x.1 +
        (referenceLatticePeriodicMomentum B (n 0, n 1)).2 * x.2 : ℝ) : ℂ)) := by
  let a := referenceLatticeMatrixApply B⁻¹ x
  have ha : referenceLatticeMatrixApply B a = x := by
    dsimp [a]
    rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
      referenceLatticeMatrixApply_one]
  have hp := referenceLatticeMatrixApply_dual_pairing B hB ((n 0 : ℝ), (n 1 : ℝ)) a
  rw [ha] at hp
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, Complex.ofReal_one, div_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.exp_add]
  congr 1
  simp only [referenceLatticePeriodicMomentum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  push_cast
  have hp' := congrArg (fun t : ℝ => (t : ℂ)) hp
  push_cast at hp'
  dsimp [a] at hp'
  linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hp'.symm

/-- The pulled Gaussian sum is the periodization at the physical point. -/
theorem referenceLatticePulledGaussian_sum_physical
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    (∑' z : ℤ × ℤ, referenceLatticePulledGaussian B
      (WithLp.toLp 2 (![ (referenceLatticeMatrixApply B⁻¹ x).1,
        (referenceLatticeMatrixApply B⁻¹ x).2 ] + ![(z.1 : ℝ), (z.2 : ℝ)]))) =
      (referenceLatticePeriodizedGaussian B x : ℂ) := by
  let a := referenceLatticeMatrixApply B⁻¹ x
  have ha : referenceLatticeMatrixApply B a = x := by
    dsimp [a]
    rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
      referenceLatticeMatrixApply_one]
  rw [referenceLatticePeriodizedGaussian, Complex.ofReal_tsum]
  apply tsum_congr
  intro z
  have hz : referenceLatticeMatrixApply B (a.1 + z.1, a.2 + z.2) =
      x + referenceLatticePeriodHom B z := by
    rw [← ha]
    simp only [referenceLatticeMatrixApply, referenceLatticePeriodHom]
    ext <;> dsimp <;> ring
  simp only [referenceLatticePulledGaussian, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((Real.pi⁻¹ * Real.exp (-(momentumNorm
    (referenceLatticeMatrixApply B (a.1 + z.1, a.2 + z.2))) ^ 2) : ℝ) : ℂ) = _
  rw [hz]
  unfold momentumNorm
  rw [Real.sq_sqrt (by positivity)]

/-- Poisson summation in physical coordinates, with its complex Fourier phases. -/
theorem referenceLatticePeriodizedGaussian_fourier
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    (referenceLatticePeriodizedGaussian B x : ℂ) =
      ∑' p : ℤ × ℤ, ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B p *
        Complex.exp (Complex.I * (((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2 : ℝ) : ℂ)) := by
  have hp := referenceLatticePulledGaussian_poisson B hB
    ![(referenceLatticeMatrixApply B⁻¹ x).1, (referenceLatticeMatrixApply B⁻¹ x).2]
  rw [referenceLatticePulledGaussian_sum_physical B hB x] at hp
  simp_rw [referenceLattice_dual_character_physical B hB x] at hp
  refine hp.trans ?_
  let e := finTwoArrowEquiv ℤ
  simpa [e, finTwoArrowEquiv] using e.tsum_eq (fun p : ℤ × ℤ =>
    ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B p *
      Complex.exp (Complex.I * (((referenceLatticePeriodicMomentum B p).1 * x.1 +
        (referenceLatticePeriodicMomentum B p).2 * x.2 : ℝ) : ℂ)))

/-- The real Fourier series of the periodized Gaussian. -/
theorem referenceLatticePeriodizedGaussian_cosine
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    referenceLatticePeriodizedGaussian B x =
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
            (referenceLatticePeriodicMomentum B p).2 * x.2)) := by
  let f := fun p : ℤ × ℤ => ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B p *
    Complex.exp (Complex.I * (((referenceLatticePeriodicMomentum B p).1 * x.1 +
      (referenceLatticePeriodicMomentum B p).2 * x.2 : ℝ) : ℂ))
  have hs : Summable f := by
    have h := (referenceLatticeGaussianSample_summable B hB).mul_left |B.det|⁻¹
    apply Summable.of_norm_bounded h
    intro p
    simp [f, referenceLatticeGaussianSample, Complex.norm_exp]
  have he := congrArg Complex.re (referenceLatticePeriodizedGaussian_fourier B hB x)
  change referenceLatticePeriodizedGaussian B x = (∑' p, f p).re at he
  rw [Complex.re_tsum hs] at he
  rw [he, ← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [f, referenceLatticeGaussianSample, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  ring

/-- The centered periodized Gaussian has a quadratic bound with the explicit
finite dual-lattice second moment. -/
theorem referenceLatticeCenteredGaussian_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    |referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0| ≤
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
          Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) *
            (momentumNorm x ^ 2 / 2) :=
  referenceLatticeCenteredGaussian_bound_of_cosineRepresentation B hB x
    (referenceLatticePeriodizedGaussian_cosine B hB)

end TiltedIsing.Impl.RG
