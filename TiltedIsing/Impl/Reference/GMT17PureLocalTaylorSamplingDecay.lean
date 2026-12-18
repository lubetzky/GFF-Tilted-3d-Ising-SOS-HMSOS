-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeRows
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-!
# Uniform moments of a smooth sampling row

Smooth cutoff probes used to sample a Taylor interpolation point have
weighted row mass bounded uniformly in the scale and volume. The interpolation
point is arbitrary and need not be a grid point. This is the sampling
estimate for the low-momentum representative, following the
cutoff and position-space argument of GMT20 §§6.1–6.4.1.
-/

@[expose] public section

open scoped BigOperators ContDiff Topology
open Filter

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- Antiperiodic inverse Fourier sum of a probe multiplier. -/
noncomputable def torusProbeKernel (L : ℝ) (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c0 L, m (adaptedMode L n) *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))

/-- The normalized two-dimensional Fourier sum scales with the inverse
square of the position dilation. -/
theorem torusProbeKernel_scale (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (m : ℝ × ℝ → ℂ) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) (x : ℝ × ℝ) :
    torusProbeKernel c0 L (fun q => m ((2 : ℝ) ^ k • q)) x =
      ((((2 : ℝ) ^ k)⁻¹ ^ 2 : ℝ) : ℂ) *
        torusProbeKernel c0 (L / 2 ^ k) m (((2 : ℝ) ^ k)⁻¹ • x) := by
  let ℓ := L / (2 : ℝ) ^ k
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let f (n : ℤ × ℤ) := m (adaptedMode ℓ n) *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode ℓ n) (((2 : ℝ) ^ k)⁻¹ • x) : ℂ))
  have hterm (n : ℤ × ℤ) :
      m ((2 : ℝ) ^ k • adaptedMode L n) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) = f n := by
    dsimp [f, ℓ]
    rw [adaptedMode_div_two_pow]
    congr 2
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  have hsum : ∑ n ∈ irModes c0 L, f n = ∑ n ∈ irModes c0 ℓ, f n :=
    (Finset.sum_subset (irModes_div_two_pow_subset c0 hc hL k) fun n _ hn => by
      dsimp only [f]
      rw [hm _ (le_planeNorm_of_not_mem_irModes hc hℓ hn), zero_mul]).symm
  unfold torusProbeKernel
  simp_rw [hterm, hsum]
  change (((L ^ 2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ irModes c0 ℓ, f n) =
    ((((2 : ℝ) ^ k)⁻¹ ^ 2 : ℝ) : ℂ) *
      ((((ℓ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c0 ℓ, f n)
  push_cast
  rw [show (ℓ : ℂ) = (L : ℂ) / 2 ^ k by simp [ℓ]]
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

private theorem norm_torusProbeKernel_weight_le (hc : 0 < c0)
    {m : ℝ × ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ m)
    (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) {L : ℝ} (hL : 0 < L) (p : ℕ) {K : ℝ}
    (hdec : ∀ y : ℝ × ℝ, ‖shellInverseFourierInterpolation m y‖ *
      ((1 + |y.1|) ^ (p + 2) * (1 + |y.2|) ^ (p + 2)) ≤ K) (x : ℝ × ℝ) :
    ‖torusProbeKernel c0 L m x‖ * scalePositionMoment L 0 p x ≤
      K * (imageRow L x.1 * imageRow L x.2) := by
  let W (y : ℝ × ℝ) := (1 + circDist L y.1) ^ p * (1 + circDist L y.2) ^ p
  have hW0 (y : ℝ × ℝ) : 0 ≤ W y := by
    have h1 := circDist_nonneg L y.1
    have h2 := circDist_nonneg L y.2
    dsimp [W]
    positivity
  let G (y : ℝ × ℝ) := shellInverseFourierInterpolation m y * (W y : ℂ)
  have hG (y : ℝ × ℝ) : ‖G y‖ ≤ K * (latticeWeight y.1 * latticeWeight y.2) := by
    have hWle : W y ≤ (1 + |y.1|) ^ p * (1 + |y.2|) ^ p := by
      dsimp [W]
      have h1 := circDist_nonneg L y.1
      have h2 := circDist_nonneg L y.2
      gcongr
      · exact circDist_le_abs L y.1
      · exact circDist_le_abs L y.2
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 y), latticeWeight, latticeWeight,
      ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖shellInverseFourierInterpolation m y‖ * ((1 + |y.1|) ^ p * (1 + |y.2|) ^ p) *
          ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2) := by gcongr
      _ = _ := by simp only [pow_add]; ring
      _ ≤ K := hdec y
  have hsum :
      (∑' j : ℤ × ℤ, imageSign j * G (x - (L * (j.1 : ℝ), L * (j.2 : ℝ)))) =
        torusProbeKernel c0 L m x * (W x : ℂ) := by
    rw [torusProbeKernel, irModeSum_eq_image hc m hsmooth hm hL, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [G, W, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul, mul_assoc]
  have h := norm_imageSeries_le hG hL x
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 x)] at h
  simpa only [scalePositionMoment, pow_zero, div_one, W] using h

private theorem hasCompactSupport_probeMultiplier {m : ℝ × ℝ → ℂ}
    (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) : HasCompactSupport m :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
    (fun q hq => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! h
      exact hq (hm q (h.le.trans (norm_le_planeNorm q))))

/-- Smooth sampling at an arbitrary interpolation point has uniform
polynomial spatial moments. The normalization is the area of a grid cell.
The constant is independent of the scale, volume, grid and point. -/
theorem torusProbeKernel_sampleRow_bound (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m)
    (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (x : ℝ × ℝ) (flip : Bool),
      (L / N) ^ 2 * (∑ j : Fin N × Fin N,
        let y := samplePoint L N j - x
        ‖torusProbeKernel c0 L (fun q => m ((2 : ℝ) ^ k • q)) (if flip then -y else y)‖ *
          scalePositionMoment L k p y) ≤ C := by
  have hcs := hasCompactSupport_probeMultiplier c0 hm
  obtain ⟨K, hK, hdec⟩ := planar_decay_pow_of_contDiff hsmooth hcs (p + 2)
  refine ⟨K * (2 * (1 + Real.pi / c0)) ^ 2, by positivity, ?_⟩
  intro k L hL N hN hmesh x flip
  let a : ℝ := 2 ^ k
  let ℓ : ℝ := L / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hℓ : 0 < ℓ := div_pos hL ha
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let R₁ (j : Fin N) := imageRow ℓ ((ℓ / N) * ((j : ℕ) : ℝ) - x.1 / a)
  let R₂ (j : Fin N) := imageRow ℓ ((ℓ / N) * ((j : ℕ) : ℝ) - x.2 / a)
  have hterm (j : Fin N × Fin N) :
      let y := samplePoint L N j - x
      ‖torusProbeKernel c0 L (fun q => m (a • q)) (if flip then -y else y)‖ *
        scalePositionMoment L k p y ≤ a⁻¹ ^ 2 * K * (R₁ j.1 * R₂ j.2) := by
    let y := samplePoint L N j - x
    change ‖torusProbeKernel c0 L (fun q => m (a • q)) (if flip then -y else y)‖ * _ ≤ _
    let z := if flip then -y else y
    have hcoord₁ : (a⁻¹ • y).1 = (ℓ / N) * ((j.1 : ℕ) : ℝ) - x.1 / a := by
      simp only [y, ℓ, samplePoint, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
      ring
    have hcoord₂ : (a⁻¹ • y).2 = (ℓ / N) * ((j.2 : ℕ) : ℝ) - x.2 / a := by
      simp only [y, ℓ, samplePoint, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
      ring
    have hweight : scalePositionMoment ℓ 0 p (a⁻¹ • y) = scalePositionMoment L k p y := by
      have hcoord (t : ℝ) : a⁻¹ * t = t / a := by ring
      simp only [scalePositionMoment, pow_zero, div_one, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, hcoord, ℓ, circDist_div _ _ ha, a]
    have hweight' : scalePositionMoment ℓ 0 p (a⁻¹ • z) = scalePositionMoment L k p y := by
      cases flip
      · exact hweight
      · change scalePositionMoment ℓ 0 p (a⁻¹ • (-y)) = _
        rw [smul_neg]
        simpa only [scalePositionMoment, Prod.fst_neg, Prod.snd_neg, circDist_neg] using hweight
    have hrow' : imageRow ℓ (a⁻¹ • z).1 * imageRow ℓ (a⁻¹ • z).2 = R₁ j.1 * R₂ j.2 := by
      cases flip
      · change imageRow ℓ (a⁻¹ • y).1 * imageRow ℓ (a⁻¹ • y).2 = _
        rw [hcoord₁, hcoord₂]
      · change imageRow ℓ (a⁻¹ • (-y)).1 * imageRow ℓ (a⁻¹ • (-y)).2 = _
        rw [smul_neg, Prod.fst_neg, Prod.snd_neg, imageRow_neg, imageRow_neg, hcoord₁, hcoord₂]
    have h := norm_torusProbeKernel_weight_le c0 hc hsmooth hm hℓ p hdec (a⁻¹ • z)
    rw [hweight', hrow'] at h
    change ‖torusProbeKernel c0 L (fun q => m (a • q)) z‖ * _ ≤ _
    rw [torusProbeKernel_scale c0 hc hL k m hm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (sq_nonneg a⁻¹)
  have hprod : ∑ j : Fin N × Fin N, R₁ j.1 * R₂ j.2 =
      (∑ r, R₁ r) * ∑ r, R₂ r := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hrow₁ := sum_imageRow_le hℓ hN (x.1 / a)
  have hrow₂ := sum_imageRow_le hℓ hN (x.2 / a)
  have hmesh' : ℓ / N ≤ Real.pi / c0 := by
    have hLN : L / N ≤ Real.pi / c0 := by
      rw [div_le_iff₀ hN']
      simpa only [mul_comm] using hmesh
    have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
    exact (div_le_div_of_nonneg_right (div_le_self hL.le ha1) hN'.le).trans hLN
  have hrow : (ℓ / N * ∑ r, R₁ r) * (ℓ / N * ∑ r, R₂ r) ≤
      (2 * (1 + Real.pi / c0)) ^ 2 := by
    have hconst : 2 * (1 + ℓ / N) ≤ 2 * (1 + Real.pi / c0) := by linarith
    have hnonneg : 0 ≤ ∑ r, R₂ r := Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
    rw [sq]
    exact mul_le_mul (hrow₁.trans hconst) (hrow₂.trans hconst) (by positivity) (by positivity)
  calc
    _ ≤ (L / N) ^ 2 * ∑ j : Fin N × Fin N, a⁻¹ ^ 2 * K * (R₁ j.1 * R₂ j.2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (by positivity)
    _ = K * ((ℓ / N * ∑ r, R₁ r) * (ℓ / N * ∑ r, R₂ r)) := by
      rw [← Finset.mul_sum, hprod]
      dsimp only [ℓ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow hK

/-- For any fixed smooth sampling multiplier, the torus row kernel has
a uniform inverse-square image error on the half-period box. -/
theorem norm_torusProbeKernel_sub_planar_le (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m)
    (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 < L → ∀ x : ℝ × ℝ,
      |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖torusProbeKernel c0 L m x - shellInverseFourierInterpolation m x‖ ≤
        C * (32 / L ^ 2 * (1 + 16 / L ^ 2)) := by
  obtain ⟨C, hC, hdec⟩ :=
    planar_decay_pow_of_contDiff hsmooth (hasCompactSupport_probeMultiplier c0 hm) 2
  refine ⟨C, hC, fun L hL x h₁ h₂ => ?_⟩
  have hb (y : ℝ × ℝ) :
      ‖shellInverseFourierInterpolation m y‖ ≤ C * (latticeWeight y.1 * latticeWeight y.2) := by
    rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hdec y
  rw [torusProbeKernel, irModeSum_eq_image hc m hsmooth hm hL]
  exact norm_imageSeries_sub_le hC hb hL x h₁ h₂

/-- At a fixed scale, every smooth sampling row kernel converges to its
planar Fourier transform, including when the displacement moves. -/
theorem tendsto_torusProbeKernel_atTop (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m)
    (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun L => torusProbeKernel c0 L m (x L)) atTop
      (𝓝 (shellInverseFourierInterpolation m x₀)) := by
  obtain ⟨C, hC, hbound⟩ := norm_torusProbeKernel_sub_planar_le c0 hc m hsmooth hm
  have hsmall : ∀ᶠ L in atTop, ‖x L - x₀‖ ≤ 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually (ge_mem_nhds one_pos)
  have hdiff : Tendsto (fun L => torusProbeKernel c0 L m (x L) -
      shellInverseFourierInterpolation m (x L)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim (r : ℝ) : Tendsto (fun L : ℝ => r / L ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have hlim' : Tendsto (fun L : ℝ => C * (32 / L ^ 2 * (1 + 16 / L ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        ((hlim 32).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hlim 16)))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
    filter_upwards [hsmall, eventually_ge_atTop (2 * ‖x₀‖ + 2)] with L ht hL
    have hn : ‖x L‖ ≤ ‖x₀‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' (x L) x₀]
    have hcoord : |(x L).1| ≤ ‖x L‖ ∧ |(x L).2| ≤ ‖x L‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    exact hbound L (by linarith [norm_nonneg x₀]) (x L)
      (by linarith [hcoord.1]) (by linarith [hcoord.2])
  have hcont := continuous_shellInverseFourierInterpolation hsmooth.continuous
    (hasCompactSupport_probeMultiplier c0 hm)
  simpa using hdiff.add ((hcont.tendsto x₀).comp hx)

end TiltedIsing.Impl.Reference.GMT20Parameters
