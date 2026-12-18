-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLocalQuadratic

/-!
# Finite sampling of Fourier probes

A Fourier multiplier on the infrared modes, including a translated
derivative probe, can be represented with the same sample grid.
The formula is exact for each color, with the inverse character on
the coefficient row. It is the algebraic sampling step for Taylor
trimming, §5.4.1 [`sec:infrared-scales`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock

variable (c0 : ℝ)

/-- The position character with the field's color sign. -/
noncomputable def signedSamplePhase (N : ℕ) (plus : Bool) (n : ℤ × ℤ)
    (j : Fin N × Fin N) : ℂ :=
  if plus then samplePhase N n j else (samplePhase N n j)⁻¹

private theorem signedSamplePhase_pair (N : ℕ) (plus : Bool) (n m : ℤ × ℤ)
    (j : Fin N × Fin N) :
    signedSamplePhase N plus n j * (signedSamplePhase N plus m j)⁻¹ =
      if plus then samplePhase N n j * (samplePhase N m j)⁻¹
      else samplePhase N m j * (samplePhase N n j)⁻¹ := by
  cases plus <;> simp [signedSamplePhase, mul_comm]

private theorem sum_samplePhase_pair (N : ℕ) (hN : 0 < N) (n m : ℤ × ℤ)
    (h1 : |(n - m).1| < N) (h2 : |(n - m).2| < N) :
    ∑ j : Fin N × Fin N, samplePhase N n j * (samplePhase N m j)⁻¹ =
      if n = m then (N : ℂ) ^ 2 else 0 := by
  simp_rw [samplePhase_pair]
  simpa only [sub_eq_zero] using sum_fin_prod_exp hN h1 h2

/-- Orthogonality of the finite sample characters for either field color. -/
theorem sum_signedSamplePhase_pair (N : ℕ) (hN : 0 < N) (plus : Bool)
    (n m : ℤ × ℤ) (h1 : |(n - m).1| < N) (h2 : |(n - m).2| < N) :
    ∑ j : Fin N × Fin N, signedSamplePhase N plus n j * (signedSamplePhase N plus m j)⁻¹ =
      if n = m then (N : ℂ) ^ 2 else 0 := by
  cases plus
  · have hswap (a b : ℤ) : |b - a| = |a - b| := by rw [← neg_sub, abs_neg]
    simp only [signedSamplePhase_pair, Bool.false_eq_true, ite_false]
    rw [sum_samplePhase_pair N hN m n]
    · simp only [eq_comm]
    · simpa only [Prod.fst_sub, hswap n.1 m.1] using h1
    · simpa only [Prod.snd_sub, hswap n.2 m.2] using h2
  · simpa only [signedSamplePhase_pair, ite_true] using sum_samplePhase_pair N hN n m h1 h2

/-- The sample coefficients of a probe whose Fourier multiplier is `F`. -/
noncomputable def fourierProbeRow (L : ℝ) (N : ℕ) (plus : Bool) (F : ℤ × ℤ → ℂ)
    (j : Fin N × Fin N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, F n * (signedSamplePhase N plus n j)⁻¹

/-- A sample field with a Fourier multiplier carried by its generator.
A coordinate monomial multiplier represents a derivative label. -/
noncomputable def modeWeightedPositionField (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ)
    (W : ℤ × ℤ → ℂ) (j : Fin N × Fin N) : Alg (irDim c0 L) :=
  ∑ n ∈ irModes c0 L, (((L : ℂ) ^ 2)⁻¹ * signedSamplePhase N plus n j * W n) • phiMode c0 L plus n w

/-- Sample a Fourier probe exactly while retaining the separate multiplier
on each generator. -/
theorem sum_fourierProbeRow_smul_weightedField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (F W : ℤ × ℤ → ℂ) :
    ∑ j : Fin N × Fin N, fourierProbeRow c0 L N plus F j •
        modeWeightedPositionField c0 L N plus w W j =
      ∑ n ∈ irModes c0 L, (((L : ℂ) ^ 2)⁻¹ * F n * W n) • phiMode c0 L plus n w := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [modeWeightedPositionField, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [smul_smul, ← Finset.sum_smul, fourierProbeRow]
  congr 1
  have hcoef (j : Fin N × Fin N) :
      (((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ irModes c0 L, F m * (signedSamplePhase N plus m j)⁻¹) *
          (((L : ℂ) ^ 2)⁻¹ * signedSamplePhase N plus n j * W n) =
        (((L : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ * W n) *
          ∑ m ∈ irModes c0 L, F m *
            (signedSamplePhase N plus n j * (signedSamplePhase N plus m j)⁻¹) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [Finset.sum_congr rfl (fun j _ => hcoef j), ← Finset.mul_sum, Finset.sum_comm]
  have horth : ∀ m ∈ irModes c0 L,
      (∑ j : Fin N × Fin N, F m * (signedSamplePhase N plus n j *
          (signedSamplePhase N plus m j)⁻¹)) =
        if n = m then F m * (N : ℂ) ^ 2 else 0 := by
    intro m hm
    have hdist (a b : ℤ) (ha : 2 * |a| < N) (hb : 2 * |b| < N) : |a - b| < N := by
      have hab := abs_sub_le a 0 b
      rw [sub_zero, zero_sub, abs_neg] at hab
      omega
    rw [← Finset.mul_sum, sum_signedSamplePhase_pair N hN plus n m
      (hdist _ _ (hgrid n hn).1 (hgrid m hm).1) (hdist _ _ (hgrid n hn).2 (hgrid m hm).2)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq, ite_eq_left hn]
  field_simp

/-- Sample a Fourier probe exactly. A smooth multiplier matching the desired
probe on the retained modes can therefore be used for a low-mode representative. -/
theorem sum_fourierProbeRow_smul_positionField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (F : ℤ × ℤ → ℂ) :
    ∑ j : Fin N × Fin N, fourierProbeRow c0 L N plus F j • positionField c0 L N plus w j =
      ∑ n ∈ irModes c0 L, (((L : ℂ) ^ 2)⁻¹ * F n) • phiMode c0 L plus n w := by
  simpa [modeWeightedPositionField, positionField, signedSamplePhase] using
    sum_fourierProbeRow_smul_weightedField c0 L N hN hgrid plus w F (fun _ => 1)

end TiltedIsing.Impl.Reference.GMT20Parameters
