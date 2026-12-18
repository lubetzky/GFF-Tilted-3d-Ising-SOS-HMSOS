-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSampling
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import Mathlib.Tactic

/-!
# Transport of translated smooth cutoff probes to the sample grid

The translated low-mode probe is a weighted sum of position fields on the
original grid. Its row is the twisted periodization of the smooth cutoff
kernel. This identifies the exact sampling formula with the analytic row
that has uniform spatial moments, for the Taylor trimming.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TwoBlock

variable (c0 : ℝ)

/-- Continuous position phase, with the sign of the selected field color. -/
noncomputable def signedProbePhase (plus : Bool) (q x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing q (if plus then x else -x) : ℂ))

private theorem samplePhase_eq_continuous {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (n : ℤ × ℤ) (j : Fin N × Fin N) :
    samplePhase N n j = signedProbePhase true (adaptedMode L n) (samplePoint L N j) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  simp only [samplePhase, signedProbePhase, ite_true]
  congr 1
  simp only [momentumPairing, adaptedMode, samplePoint]
  push_cast
  field_simp

/-- The continuous phase at a grid site is the signed sample phase. -/
theorem signedSamplePhase_eq_signedProbePhase {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (plus : Bool) (n : ℤ × ℤ) (j : Fin N × Fin N) :
    signedSamplePhase N plus n j = signedProbePhase plus (adaptedMode L n) (samplePoint L N j) := by
  rw [signedSamplePhase, samplePhase_eq_continuous hL hN]
  cases plus
  · simp [signedProbePhase, ← Complex.exp_neg, momentumPairing]
    congr 1
    ring
  · rfl

private theorem continuousPhase_mul_inv_sample {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (plus : Bool) (n : ℤ × ℤ) (x : ℝ × ℝ) (j : Fin N × Fin N) :
    signedProbePhase plus (adaptedMode L n) x * (signedSamplePhase N plus n j)⁻¹ =
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n)
        (if plus then x - samplePoint L N j else samplePoint L N j - x) : ℂ)) := by
  cases plus <;> simp only [signedSamplePhase, signedProbePhase, ite_true, ite_false,
    Bool.false_eq_true, samplePhase_eq_continuous hL hN, ← Complex.exp_neg,
    ← Complex.exp_add]
  all_goals
    congr 1
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg]
    ring

/-- The finite Fourier probe row is the translated torus kernel multiplied
by the grid cell area. The sign of the displacement is fixed by the color. -/
theorem fourierProbeRow_translated_eq_torusProbeKernel {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (plus : Bool) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (j : Fin N × Fin N) :
    fourierProbeRow c0 L N plus
        (fun n => m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x) j =
      ((((L / N) ^ 2 : ℝ) : ℂ)) *
        torusProbeKernel c0 L m (if plus then x - samplePoint L N j else samplePoint L N j - x) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold fourierProbeRow torusProbeKernel
  simp only [mul_assoc, continuousPhase_mul_inv_sample hL hN]
  rw [← mul_assoc]
  push_cast
  field_simp

/-- Signed readout of a translated cutoff probe as a grid sum. -/
theorem translatedCutoffProbe_eq_gridSum {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    ∑ n ∈ irModes c0 L,
        ((((L : ℂ) ^ 2)⁻¹ * (m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x))) •
          phiMode c0 L plus n w =
      ∑ j : Fin N × Fin N,
        (((((L / N) ^ 2 : ℝ) : ℂ)) *
          torusProbeKernel c0 L m (if plus then x - samplePoint L N j else samplePoint L N j - x)) •
          positionField c0 L N plus w j := by
  rw [← sum_fourierProbeRow_smul_positionField c0 L N hN hgrid plus w]
  exact Finset.sum_congr rfl fun j _ => by rw [fourierProbeRow_translated_eq_torusProbeKernel c0 hL hN]

/-- The exact signed coefficient row has a uniform weighted mass across
all dyadic scales, volumes, interpolation points and both field colors. -/
theorem fourierProbeRow_translated_bound (hc : 0 < c0) (m : ℝ × ℝ → ℂ)
    (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (x : ℝ × ℝ) (plus : Bool),
      ∑ j : Fin N × Fin N,
        ‖fourierProbeRow c0 L N plus
          (fun n => m ((2 : ℝ) ^ k • adaptedMode L n) *
            signedProbePhase plus (adaptedMode L n) x) j‖ *
          scalePositionMoment L k p (samplePoint L N j - x) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := torusProbeKernel_sampleRow_bound c0 hc m hsmooth hm p
  refine ⟨C, hC, fun k L hL N hN hmesh x plus => ?_⟩
  have h := hbound k hL hN hmesh x plus
  rw [Finset.mul_sum] at h
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans h
  rw [fourierProbeRow_translated_eq_torusProbeKernel c0 hL.ne' hN plus
    (fun q => m ((2 : ℝ) ^ k • q)) x j, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg (L / N)), mul_assoc]
  simp only [neg_sub]

end TiltedIsing.Impl.Reference.GMT20Parameters
