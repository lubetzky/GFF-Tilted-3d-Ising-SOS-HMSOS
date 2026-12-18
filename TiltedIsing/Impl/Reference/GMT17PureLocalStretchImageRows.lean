-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-!
# Stretched-exponential moments under antiperiodic periodization

This bound transports a planar stretched-exponential reserve through
the image sum. Combined with the smooth cutoff row it supplies the
pointwise majorant for the scale-dependent spatial norm.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- The largest of the two shortest coordinate distances on the square torus. -/
noncomputable def quotientRadius (L : ℝ) (x : ℝ × ℝ) : ℝ :=
  max (circDist L x.1) (circDist L x.2)

theorem quotientRadius_le_norm (L : ℝ) (x : ℝ × ℝ) : quotientRadius L x ≤ ‖x‖ := by
  rw [quotientRadius, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max (circDist_le_abs _ _) (circDist_le_abs _ _)

private theorem norm_decay_mul_sqrtWeight_le {G : ℝ × ℝ → ℂ} {C K b : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hdec : ∀ x, ‖G x‖ ≤ C * Real.exp (-b * Real.sqrt ‖x‖))
    (hpoly : ∀ x : ℝ × ℝ, ‖G x‖ * ((1 + |x.1|) ^ 4 * (1 + |x.2|) ^ 4) ≤ K)
    (L : ℝ) (x : ℝ × ℝ) :
    ‖G x‖ * Real.exp (b / 2 * Real.sqrt (quotientRadius L x)) ≤
      Real.sqrt (C * K) * (latticeWeight x.1 * latticeWeight x.2) := by
  let e := Real.exp (b / 2 * Real.sqrt (quotientRadius L x))
  let a := (1 + |x.1|) ^ 2 * (1 + |x.2|) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have he : 0 < e := Real.exp_pos _
  have he2 : e ^ 2 ≤ Real.exp (b * Real.sqrt ‖x‖) := by
    dsimp only [e]
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (quotientRadius_le_norm L x)) hb
    linarith
  have hnormexp : ‖G x‖ * e ^ 2 ≤ C := by
    calc
      _ ≤ (C * Real.exp (-b * Real.sqrt ‖x‖)) * Real.exp (b * Real.sqrt ‖x‖) :=
        mul_le_mul (hdec x) he2 (sq_nonneg e) (by positivity)
      _ = C := by rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have hnormpoly : ‖G x‖ * a ^ 2 ≤ K := by
    have ha' : a ^ 2 = (1 + |x.1|) ^ 4 * (1 + |x.2|) ^ 4 := by dsimp [a]; ring
    rw [ha']
    exact hpoly x
  have hsq : (‖G x‖ * e * a) ^ 2 ≤ (Real.sqrt (C * K)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hC hK)]
    calc
      _ = (‖G x‖ * e ^ 2) * (‖G x‖ * a ^ 2) := by ring
      _ ≤ _ := mul_le_mul hnormexp hnormpoly (by positivity) hC
  change ‖G x‖ * e ≤ _
  rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ ha]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- The antiperiodic image estimate with an explicit constant, usable for
families with a common planar decay and moment bound. -/
theorem norm_torusProbeKernel_sqrtWeight_le_of_decay_and_moment (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {C K b : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hdec : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation m x‖ ≤
      C * Real.exp (-b * Real.sqrt ‖x‖))
    (hp : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation m x‖ *
      ((1 + |x.1|) ^ 4 * (1 + |x.2|) ^ 4) ≤ K)
    {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    ‖torusProbeKernel c0 L m x‖ * Real.exp (b / 2 * Real.sqrt (quotientRadius L x)) ≤
      Real.sqrt (C * K) * (imageRow L x.1 * imageRow L x.2) := by
  let W (y : ℝ × ℝ) := Real.exp (b / 2 * Real.sqrt (quotientRadius L y))
  let G (y : ℝ × ℝ) := shellInverseFourierInterpolation m y * (W y : ℂ)
  have hG (y : ℝ × ℝ) :
      ‖G y‖ ≤ Real.sqrt (C * K) * (latticeWeight y.1 * latticeWeight y.2) := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact norm_decay_mul_sqrtWeight_le hC hK hb hdec hp L y
  have hsum :
      (∑' j : ℤ × ℤ, imageSign j * G (x - (L * (j.1 : ℝ), L * (j.2 : ℝ)))) =
        torusProbeKernel c0 L m x * (W x : ℂ) := by
    rw [torusProbeKernel, irModeSum_eq_image hc m hsmooth hm hL, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [G, W, quotientRadius, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul, mul_assoc]
  have h := norm_imageSeries_le hG hL x
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  exact h

/-- Periodization preserves a positive fraction of the planar stretched
exponential and leaves a summable inverse-square image-row majorant.
The estimate holds for any volume and any displacement. -/
theorem norm_torusProbeKernel_sqrtWeight_le_of_decay (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hdec : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation m x‖ ≤
      C * Real.exp (-b * Real.sqrt ‖x‖)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {L : ℝ}, 0 < L → ∀ x : ℝ × ℝ,
      ‖torusProbeKernel c0 L m x‖ * Real.exp (b / 2 * Real.sqrt (quotientRadius L x)) ≤
        A * (imageRow L x.1 * imageRow L x.2) := by
  have hcs : HasCompactSupport m :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
      (fun q hq => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra! h
        exact hq (hm q (h.le.trans (norm_le_planeNorm q))))
  obtain ⟨K, hK, hp⟩ := planar_decay_pow_of_contDiff hsmooth hcs 4
  refine ⟨Real.sqrt (C * K), Real.sqrt_nonneg _, ?_⟩
  exact fun hL x =>
    norm_torusProbeKernel_sqrtWeight_le_of_decay_and_moment c0 hc m hsmooth hm
      hC hK hb hdec hp hL x

/-- Rooted grid summation with an explicit pointwise image constant. -/
theorem torusProbeKernel_sampleRow_sqrtWeight_le_of_imageBound (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {A b : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ {L : ℝ}, 0 < L → ∀ x : ℝ × ℝ,
      ‖torusProbeKernel c0 L m x‖ * Real.exp (b / 2 * Real.sqrt (quotientRadius L x)) ≤
        A * (imageRow L x.1 * imageRow L x.2))
    (k : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hmesh : L ≤ N * (Real.pi / c0)) (x : ℝ × ℝ) (flip : Bool) :
    (L / N) ^ 2 * (∑ j : Fin N × Fin N,
      let y := samplePoint L N j - x
      ‖torusProbeKernel c0 L (fun q => m ((2 : ℝ) ^ k • q)) (if flip then -y else y)‖ *
        Real.exp (b / 2 * Real.sqrt (quotientRadius (L / 2 ^ k) (((2 : ℝ) ^ k)⁻¹ • y)))) ≤
      A * (2 * (1 + Real.pi / c0)) ^ 2 := by
  let a : ℝ := 2 ^ k
  let ℓ := L / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hℓ : 0 < ℓ := div_pos hL ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let R (d : ℝ) (r : Fin N) := imageRow ℓ ((ℓ / N) * ((r : ℕ) : ℝ) - d / a)
  have ht (j : Fin N × Fin N) :
      let y := samplePoint L N j - x
      ‖torusProbeKernel c0 L (fun q => m (a • q)) (if flip then -y else y)‖ *
        Real.exp (b / 2 * Real.sqrt (quotientRadius ℓ (a⁻¹ • y))) ≤
        a⁻¹ ^ 2 * A * (R x.1 j.1 * R x.2 j.2) := by
    let y := samplePoint L N j - x
    let z := if flip then -y else y
    have h₁ : (a⁻¹ • y).1 = (ℓ / N) * ((j.1 : ℕ) : ℝ) - x.1 / a := by
      simp only [y, ℓ, samplePoint, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
      ring
    have h₂ : (a⁻¹ • y).2 = (ℓ / N) * ((j.2 : ℕ) : ℝ) - x.2 / a := by
      simp only [y, ℓ, samplePoint, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
      ring
    have hs : quotientRadius ℓ (a⁻¹ • z) = quotientRadius ℓ (a⁻¹ • y) := by
      cases flip <;> simp [z, smul_neg, quotientRadius, circDist_neg]
    have hr : imageRow ℓ (a⁻¹ • z).1 * imageRow ℓ (a⁻¹ • z).2 = R x.1 j.1 * R x.2 j.2 := by
      cases flip
      · change imageRow ℓ (a⁻¹ • y).1 * imageRow ℓ (a⁻¹ • y).2 = _
        rw [h₁, h₂]
      · change imageRow ℓ (a⁻¹ • (-y)).1 * imageRow ℓ (a⁻¹ • (-y)).2 = _
        rw [smul_neg, Prod.fst_neg, Prod.snd_neg, imageRow_neg, imageRow_neg, h₁, h₂]
    have h := hbound hℓ (a⁻¹ • z)
    rw [hs, hr] at h
    change ‖torusProbeKernel c0 L (fun q => m (a • q)) z‖ * _ ≤ _
    rw [torusProbeKernel_scale c0 hc hL k m hm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg a⁻¹)
  have hprod : ∑ j : Fin N × Fin N, R x.1 j.1 * R x.2 j.2 =
      (∑ j, R x.1 j) * ∑ j, R x.2 j := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hmesh' : ℓ / N ≤ Real.pi / c0 := by
    have hLN : L / N ≤ Real.pi / c0 := (div_le_iff₀ hN').mpr (by simpa [mul_comm] using hmesh)
    have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
    exact (div_le_div_of_nonneg_right (div_le_self hL.le ha1) hN'.le).trans hLN
  have hr (d : ℝ) : ℓ / N * ∑ r, R d r ≤ 2 * (1 + Real.pi / c0) :=
    (sum_imageRow_le hℓ hN (d / a)).trans (by linarith)
  have hr0 (d : ℝ) : 0 ≤ ℓ / N * ∑ r, R d r :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _)
  calc
    _ ≤ (L / N) ^ 2 * ∑ j : Fin N × Fin N, a⁻¹ ^ 2 * A * (R x.1 j.1 * R x.2 j.2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ht j) (by positivity)
    _ = A * ((ℓ / N * ∑ r, R x.1 r) * (ℓ / N * ∑ r, R x.2 r)) := by
      rw [← Finset.mul_sum, hprod]
      dsimp only [ℓ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul (hr x.1) (hr x.2) (hr0 _) (by positivity)) hA

/-- The rescaled row has bounded stretched-exponential mass, uniformly
at any translated point, in both color orientations. -/
theorem torusProbeKernel_sampleRow_sqrtWeight_le_of_decay (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hdec : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation m x‖ ≤
      C * Real.exp (-b * Real.sqrt ‖x‖)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (x : ℝ × ℝ) (flip : Bool),
      (L / N) ^ 2 * (∑ j : Fin N × Fin N,
        let y := samplePoint L N j - x
        ‖torusProbeKernel c0 L (fun q => m ((2 : ℝ) ^ k • q)) (if flip then -y else y)‖ *
          Real.exp (b / 2 * Real.sqrt (quotientRadius (L / 2 ^ k) (((2 : ℝ) ^ k)⁻¹ • y)))) ≤ D := by
  obtain ⟨A, hA, hbound⟩ := norm_torusProbeKernel_sqrtWeight_le_of_decay c0 hc m hsmooth hm
    hC hb hdec
  exact ⟨A * (2 * (1 + Real.pi / c0)) ^ 2, by positivity,
    fun k {_} hL {_} hN hmesh x flip =>
      torusProbeKernel_sampleRow_sqrtWeight_le_of_imageBound c0 hc m hm
        hA hbound k hL hN hmesh x flip⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
