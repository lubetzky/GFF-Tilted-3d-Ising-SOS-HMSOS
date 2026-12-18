-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceGram
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # Discrete Fourier Gram vectors

The equal-modulus factorization for the reciprocal-grid formula in
the proof of Corollary 5.35 [`cor:infrared-torus`]. The Hilbert space is the actual normalized counting
measure on the sampled momenta, with no eigenvalue inverses in its
measure. Zeros of the multiplier are allowed.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Normalized discrete momentum measure on a finite reciprocal grid. -/
@[expose] noncomputable def infraredDiscreteMomentumMeasure {ι : Type*}
    (S : Finset ι) (point : ι → ℝ × ℝ) (v : ℝ) : Measure (ℝ × ℝ) :=
  ∑ i ∈ S, ENNReal.ofReal v • Measure.dirac (point i)

/-- Every symbol is integrable on the finite discrete momentum measure. -/
theorem infraredDiscreteMomentum_integrable {ι : Type*}
    (S : Finset ι) (point : ι → ℝ × ℝ) (v : ℝ) (f : ℝ × ℝ → ℂ) :
    Integrable f (infraredDiscreteMomentumMeasure S point v) := by
  apply integrable_finsetSum_measure.mpr
  intro i hi
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Integration is precisely the normalized discrete Fourier sum. -/
theorem infraredDiscreteMomentum_integral {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ι) (point : ι → ℝ × ℝ) (v : ℝ) (hv : 0 ≤ v) (f : ℝ × ℝ → E) :
    (∫ q, f q ∂infraredDiscreteMomentumMeasure S point v) =
      v • ∑ i ∈ S, f (point i) := by
  rw [infraredDiscreteMomentumMeasure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hv,
      Finset.smul_sum]
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Discrete plane-wave Gram vectors and their exact squared norms.
This is the source's discrete equal-modulus factorization, valid for
all boundary shifts, singular symbols and nonorthogonal period bases. -/
theorem infraredDiscreteGram_representation {ι : Type*}
    (S : Finset ι) (point : ι → ℝ × ℝ) (v : ℝ) (hv : 0 ≤ v)
    (m : ℝ × ℝ → ℂ) :
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S point v),
      (∀ x y, (v : ℂ) * (∑ i ∈ S, m (point i) * Complex.exp
        (Complex.I * (momentumPairing (point i) (x - y) : ℂ))) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = v * ∑ i ∈ S, ‖m (point i)‖) ∧
      (∀ y, ‖B y‖ ^ 2 = v * ∑ i ∈ S, ‖m (point i)‖) := by
  obtain ⟨A, B, hinner, hA, hB⟩ :=
    infraredGram_representation (infraredDiscreteMomentum_integrable S point v m)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro x y
    simpa only [infraredDiscreteMomentum_integral S point v hv,
      Complex.real_smul] using hinner x y
  · intro x
    simpa only [infraredDiscreteMomentum_integral S point v hv, smul_eq_mul] using hA x
  · intro y
    simpa only [infraredDiscreteMomentum_integral S point v hv, smul_eq_mul] using hB y

/-- A bounded symbol costs its supremum times the normalized number of
modes in the squared Gram norms (the proof of Corollary 5.35 [`cor:infrared-torus`]). -/
theorem infraredDiscreteGram_bound {ι : Type*}
    (S : Finset ι) (point : ι → ℝ × ℝ) (v cap : ℝ) (hv : 0 ≤ v)
    (m : ℝ × ℝ → ℂ) (hm : ∀ i ∈ S, ‖m (point i)‖ ≤ cap) :
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S point v),
      (∀ x y, (v : ℂ) * (∑ i ∈ S, m (point i) * Complex.exp
        (Complex.I * (momentumPairing (point i) (x - y) : ℂ))) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ v * S.card * cap) ∧
      (∀ y, ‖B y‖ ^ 2 ≤ v * S.card * cap) := by
  obtain ⟨A, B, hi, hA, hB⟩ := infraredDiscreteGram_representation S point v hv m
  have hb : v * ∑ i ∈ S, ‖m (point i)‖ ≤ v * S.card * cap := by
    calc
      _ ≤ v * ∑ _i ∈ S, cap := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hm) hv
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  exact ⟨A, B, hi, fun x => (hA x).le.trans hb, fun y => (hB y).le.trans hb⟩

end TiltedIsing.Impl.RG
