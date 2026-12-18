-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPeriodization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Fourier second-moment bound for the centered potential -/

public section

namespace TiltedIsing.Impl.RG

/-- A cosine increment is bounded by half the squared phase. -/
theorem referenceLattice_one_sub_cos_le (t : ℝ) :
    1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h := Real.sin_sq_le_sq (x := t / 2)
  have hc := Real.cos_two_mul_eq_one_sub (t / 2)
  have ht : 2 * (t / 2) = t := by ring
  rw [ht] at hc
  nlinarith

/-- A nonnegative cosine series has a quadratic bound controlled by its
second moment. The phase bound can be supplied by the dual-lattice pairing. -/
theorem referenceLattice_cosineSeries_quadratic_bound
    {ι : Type*} (a q θ : ι → ℝ) (R : ℝ)
    (ha : ∀ i, 0 ≤ a i) (_hR : 0 ≤ R)
    (hphase : ∀ i, |θ i| ≤ |q i| * R)
    (hs : Summable (fun i => a i * q i ^ 2)) :
    Summable (fun i => a i * (1 - Real.cos (θ i))) ∧
      (∑' i, a i * (1 - Real.cos (θ i))) ≤
        (∑' i, a i * q i ^ 2) * (R ^ 2 / 2) := by
  have hterm (i : ι) : a i * (1 - Real.cos (θ i)) ≤
      (a i * q i ^ 2) * (R ^ 2 / 2) := by
    have hp := hphase i
    have hsq : θ i ^ 2 ≤ q i ^ 2 * R ^ 2 := by
      have hh : |θ i| ^ 2 ≤ (|q i| * R) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hp 2
      simpa [mul_pow, sq_abs] using hh
    have hc := referenceLattice_one_sub_cos_le (θ i)
    nlinarith [mul_nonneg (ha i) (show q i ^ 2 * R ^ 2 / 2 - (1 - Real.cos (θ i)) ≥ 0 by linarith)]
  have hnonneg (i : ι) : 0 ≤ a i * (1 - Real.cos (θ i)) :=
    mul_nonneg (ha i) (sub_nonneg.mpr (Real.cos_le_one _))
  have hmajor : Summable (fun i => (a i * q i ^ 2) * (R ^ 2 / 2)) := hs.mul_right _
  have hsum := Summable.of_nonneg_of_le hnonneg hterm hmajor
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' i, (a i * q i ^ 2) * (R ^ 2 / 2) := hsum.tsum_le_tsum hterm hmajor
    _ = _ := tsum_mul_right

/-- At fixed invertible period matrix, Gaussian cosine increments are bounded
by the finite second momentum moment. -/
theorem referenceLatticeGaussian_cosine_increment_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (θ : ℤ × ℤ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hphase : ∀ p, |θ p| ≤ momentumNorm (referenceLatticePeriodicMomentum B p) * R) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
        (1 - Real.cos (θ p))) ∧
      (∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          (1 - Real.cos (θ p))) ≤
      (∑' p : ℤ × ℤ, momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) *
          (R ^ 2 / 2) := by
  have h := referenceLattice_cosineSeries_quadratic_bound
    (fun p : ℤ × ℤ => Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4))
    (fun p => momentumNorm (referenceLatticePeriodicMomentum B p)) θ R
    (fun _ => (Real.exp_pos _).le) hR
    (fun p => by simpa [abs_of_nonneg (momentumNorm_nonneg _)] using hphase p)
    (by simpa [mul_comm] using referenceLatticeGaussianSample_secondMoment_summable B hB)
  simpa [mul_comm] using h

/-- The Euclidean pairing is bounded by the product of the momentum norms. -/
theorem referenceLattice_abs_pairing_le (q x : ℝ × ℝ) :
    |q.1 * x.1 + q.2 * x.2| ≤ momentumNorm q * momentumNorm x := by
  have hq : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hx : 0 ≤ momentumNorm x := momentumNorm_nonneg x
  have hq2 : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hx2 : momentumNorm x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hs : (q.1 * x.2 - q.2 * x.1) ^ 2 ≥ 0 := sq_nonneg _
  have hp : 0 ≤ momentumNorm q * momentumNorm x := mul_nonneg hq hx
  have habs : 0 ≤ |q.1 * x.1 + q.2 * x.2| := abs_nonneg _
  have heq : |q.1 * x.1 + q.2 * x.2| ^ 2 =
      (q.1 * x.1 + q.2 * x.2) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (momentumNorm q * momentumNorm x -
    |q.1 * x.1 + q.2 * x.2|), mul_self_nonneg (momentumNorm q * momentumNorm x)]

/-- The Gaussian increment bound for the actual dual-lattice pairing. -/
theorem referenceLatticeGaussian_pairing_increment_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
        (1 - Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2))) ∧
    (∑' p : ℤ × ℤ,
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
        (1 - Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2))) ≤
      (∑' p : ℤ × ℤ, momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) *
          (momentumNorm x ^ 2 / 2) := by
  exact referenceLatticeGaussian_cosine_increment_bound B hB
    (fun p => (referenceLatticePeriodicMomentum B p).1 * x.1 +
      (referenceLatticePeriodicMomentum B p).2 * x.2)
    (momentumNorm x) (momentumNorm_nonneg x)
    (fun p => referenceLattice_abs_pairing_le _ _)

/-- The Gaussian cosine series is absolutely summable on an invertible dual lattice. -/
theorem referenceLatticeGaussian_cosine_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
        Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2)) := by
  have hs : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) := by
    simpa only [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using referenceLatticeGaussianSample_summable B hB
  apply Summable.of_norm_bounded hs
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [Real.abs_cos_le_one ((referenceLatticePeriodicMomentum B p).1 * x.1 +
    (referenceLatticePeriodicMomentum B p).2 * x.2), Real.exp_pos
      (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)]

/-- The difference of Gaussian cosine sums is the nonnegative increment series. -/
theorem referenceLatticeGaussian_cosine_difference
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    (∑' p : ℤ × ℤ, Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) -
      (∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
            (referenceLatticePeriodicMomentum B p).2 * x.2)) =
      ∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          (1 - Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
            (referenceLatticePeriodicMomentum B p).2 * x.2)) := by
  have hs : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) := by
    simpa only [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] using referenceLatticeGaussianSample_summable B hB
  rw [← hs.tsum_sub (referenceLatticeGaussian_cosine_summable B hB x)]
  apply tsum_congr
  intro p
  ring

/-- A Gaussian Poisson identity gives a quadratic bound for the centered
periodized potential. The identity is isolated here as a separate input. -/
theorem referenceLatticeCenteredGaussian_bound_of_poisson
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ)
    (hpoisson : referenceLatticePeriodizedGaussian B 0 -
      referenceLatticePeriodizedGaussian B x =
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          (1 - Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
            (referenceLatticePeriodicMomentum B p).2 * x.2)))) :
    |referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0| ≤
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
          Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) *
            (momentumNorm x ^ 2 / 2) := by
  obtain ⟨hs, hb⟩ := referenceLatticeGaussian_pairing_increment_bound B hB x
  have hn : 0 ≤ ∑' p : ℤ × ℤ,
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
        (1 - Real.cos ((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2)) :=
    tsum_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _)))
  have hpos : 0 ≤ referenceLatticePeriodizedGaussian B 0 -
      referenceLatticePeriodizedGaussian B x := by
    rw [hpoisson]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) hn
  rw [abs_of_nonpos (by linarith : referenceLatticePeriodizedGaussian B x -
    referenceLatticePeriodizedGaussian B 0 ≤ 0)]
  rw [show -(referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0) =
    referenceLatticePeriodizedGaussian B 0 - referenceLatticePeriodizedGaussian B x by ring, hpoisson]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)

/-- A Fourier cosine representation supplies the centered Poisson identity
and therefore the quadratic bound. -/
theorem referenceLatticeCenteredGaussian_bound_of_cosineRepresentation
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ)
    (hfourier : ∀ y : ℝ × ℝ, referenceLatticePeriodizedGaussian B y =
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4) *
          Real.cos ((referenceLatticePeriodicMomentum B p).1 * y.1 +
            (referenceLatticePeriodicMomentum B p).2 * y.2))) :
    |referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0| ≤
      |B.det|⁻¹ * (∑' p : ℤ × ℤ,
        momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
          Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4)) *
            (momentumNorm x ^ 2 / 2) := by
  apply referenceLatticeCenteredGaussian_bound_of_poisson B hB x
  rw [hfourier 0, hfourier x, ← mul_sub]
  congr 1
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Real.cos_zero, mul_one]
  exact referenceLatticeGaussian_cosine_difference B hB x

end TiltedIsing.Impl.RG
