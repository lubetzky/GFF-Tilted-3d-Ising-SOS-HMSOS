-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimWord
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-! # Pointwise bound for the smooth Taylor sampler

Image summation leaves a positive stretched-exponential decay with the
rescaled cell-area prefactor. Pointwise control is needed when the
external pin fixes the replacement site before the input word is summed.
-/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- The smooth sampled field on a torus at least one rescaled unit wide
has a common pointwise envelope around its evaluation point. -/
theorem norm_fourierProbeRow_taylorTrimCutoff_le (hc : 0 < c0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        ∀ (plus : Bool) (x : ℝ × ℝ) (j : Fin N × Fin N),
          ‖fourierProbeRow c0 L N plus (fun n =>
            taylorTrimCutoff c0 k (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x) j‖ ≤
          A * ((L / 2^k) / N)^2 *
            Real.exp (-b * Real.sqrt (quotientRadius (L / 2^k)
              (((2 : ℝ)^k)⁻¹ • (samplePoint L N j - x)))) := by
  obtain ⟨C, d, hC, hd, hdec⟩ := taylorSamplingProfile_planar_decay c0 hc
  have hsmooth : ContDiff ℝ ∞ (taylorSamplingProfile c0) :=
    (taylorSamplingProfile_gevrey c0 hc).1
  have hm : ∀ q, c0 ≤ planeNorm q → taylorSamplingProfile c0 q = 0 :=
    fun _ hq => taylorSamplingProfile_eq_zero c0 hc hq
  obtain ⟨K, hK, hrow⟩ := norm_torusProbeKernel_sqrtWeight_le_of_decay c0 hc
    (taylorSamplingProfile c0) hsmooth hm hC.le hd.le hdec
  refine ⟨16 * K + 1, d / 2, by positivity, by positivity, ?_⟩
  intro k L hL N hN plus x j
  let a : ℝ := 2^k
  let ℓ := L / a
  let v := samplePoint L N j - x
  let w := if plus then -v else v
  have ha : 0 < a := by dsimp [a]; positivity
  have hLpos : 0 < L := ha.trans_le hL
  have hℓ : 1 ≤ ℓ := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using hL)
  have hw : quotientRadius ℓ (a⁻¹ • w) = quotientRadius ℓ (a⁻¹ • v) := by
    cases plus <;> simp [w, smul_neg, quotientRadius, circDist_neg]
  let E := Real.exp (d / 2 * Real.sqrt (quotientRadius ℓ (a⁻¹ • v)))
  have hE : 0 < E := Real.exp_pos _
  have hi := hrow (lt_of_lt_of_le zero_lt_one hℓ) (a⁻¹ • w)
  rw [hw] at hi
  have hKern : ‖torusProbeKernel c0 ℓ (taylorSamplingProfile c0) (a⁻¹ • w)‖ ≤
      (16 * K + 1) * E⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hE]
    refine hi.trans ?_
    calc
      _ ≤ K * (4 * 4) := mul_le_mul_of_nonneg_left
        (mul_le_mul (imageRow_le_four hℓ _) (imageRow_le_four hℓ _)
          (imageRow_nonneg _ _) (by norm_num)) hK
      _ ≤ _ := by linarith
  rw [fourierProbeRow_translated_eq_torusProbeKernel c0 hLpos.ne' hN plus
      (taylorTrimCutoff c0 k) x j,
    show (if plus then x - samplePoint L N j else samplePoint L N j - x) = w by
      cases plus <;> simp [w, v, neg_sub]]
  change ‖(((L / N)^2 : ℝ) : ℂ) *
    torusProbeKernel c0 L (fun q => taylorSamplingProfile c0 ((2 : ℝ)^k • q)) w‖ ≤ _
  rw [torusProbeKernel_scale c0 hc hLpos k (taylorSamplingProfile c0) hm,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (L / N)^2 * (a⁻¹ ^ 2 * ((16 * K + 1) * E⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKern (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      dsimp only [E, ℓ, v, a]
      rw [← Real.exp_neg]
      simp only [neg_mul]
      ring

end TiltedIsing.Impl.Reference.GMT20Parameters
