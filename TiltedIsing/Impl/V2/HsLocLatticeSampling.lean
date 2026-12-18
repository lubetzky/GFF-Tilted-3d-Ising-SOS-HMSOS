/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Ported from https://github.com/amelieloher/hoermander-rothschild-stein @ f589d78,
Hormander/B/Fractional/Young.lean (Apache-2.0).
Adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TiltedIsing.Impl.V2.HsLocFourierPairing
public import TiltedIsing.Impl.V2.HsLocPeetreKernel

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

noncomputable section

public section

/-- Weighted Cauchy–Schwarz, from `Hormander.B.sq_lintegral_le`. -/
private theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (k h : α → ℝ≥0∞) (hk : AEMeasurable k μ) (hh : AEMeasurable h μ) :
    (∫⁻ a, k a * h a ∂μ) ^ 2 ≤ (∫⁻ a, k a ∂μ) * ∫⁻ a, k a * h a ^ 2 ∂μ := by
  have hk' : AEMeasurable (fun a => k a ^ (1/2 : ℝ)) μ := hk.pow_const _
  have hkh : AEMeasurable (fun a => k a ^ (1/2 : ℝ) * h a) μ := hk'.mul hh
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hk' hkh
  have e1 (a) : k a * h a = k a ^ (1/2 : ℝ) * (k a ^ (1/2 : ℝ) * h a) := by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 (a) : (k a ^ (1/2 : ℝ)) ^ (2 : ℝ) = k a := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have e3 (a) : (k a ^ (1/2 : ℝ) * h a) ^ (2 : ℝ) = k a * h a ^ 2 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
    norm_cast
  simp only [Pi.mul_apply, e2, e3] at H
  rw [lintegral_congr e1]
  calc
    _ ≤ ((∫⁻ a, k a ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ a, k a * h a ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
      pow_le_pow_left' H 2
    _ = _ := by
      have hs (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ 2 = x := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [mul_pow, hs, hs]

/-- The complex exponential samples on a window satisfy a uniform finite square-sum bound. -/
theorem hsLocS2_exponential_samples (s : ℝ) (hs : 0 < s) (j : ℕ)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : BesselPotentialSpace Plane ℂ (-s) 2,
      ∃ φ : (ℤ × ℤ) → 𝓢(Plane, ℂ),
        (∀ m x, φ m x = (χ x : ℂ) *
          Complex.exp ((↑(-2 * Real.pi * ⟪x, hsLocWindowFrequency j m⟫)) * Complex.I)) ∧
        ∀ T : Finset (ℤ × ℤ),
          ∑ m ∈ T, (modeWeight s m * ‖v.toDistr (φ m)‖) ^ 2 ≤ C * ‖v‖ ^ 2 := by
  let θ := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hχ)
  obtain ⟨K, hK, hk⟩ := hsLocWindow_kernels_le s hs j θ
  obtain ⟨B, hB, hb⟩ := hsLocKernelEnvelope_sum_le j
  let J : ℝ := ∫ p, hsLocKernelEnvelope p
  have hJ : 0 ≤ J := integral_nonneg fun p ↦ by unfold hsLocKernelEnvelope; positivity
  refine ⟨K ^ 2 * max 1 J * B, by positivity, fun v ↦ ?_⟩
  choose φ hφ hi he using fun m : ℤ × ℤ ↦
    hsLocS2_pairing_eq_integral s v hχ hc (hsLocWindowFrequency j m)
  refine ⟨φ, hφ, fun T ↦ ?_⟩
  let W := 𝓕 v.toLp
  let f (p : Plane) : ℝ≥0∞ := ‖W p‖ₑ
  let k (m : ℤ × ℤ) (p : Plane) : ℝ≥0∞ :=
    ENNReal.ofReal (hsLocKernelEnvelope (p - hsLocWindowFrequency j m))
  have hf : AEMeasurable f volume := (Lp.aestronglyMeasurable W).aemeasurable.enorm
  have hkm (m) : Measurable (k m) := by
    unfold k hsLocKernelEnvelope
    fun_prop
  have hmass (m) : (∫⁻ p, k m p) = ENNReal.ofReal J := by
    obtain ⟨hm, heq⟩ := hsLocKernelEnvelope_integral_sub (hsLocWindowFrequency j m)
    rw [← ofReal_integral_eq_lintegral_ofReal hm, heq]
    exact .of_forall fun p ↦ by unfold hsLocKernelEnvelope; positivity
  have hnorm : (∫⁻ p, f p ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2,
      ← BesselPotentialSpace.norm_fourier_toLp_eq v, ofReal_norm, Lp.enorm_def]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (Lp.aestronglyMeasurable W)]
    norm_num
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [f, W]
  let a (m : ℤ × ℤ) := modeWeight s m * ‖v.toDistr (φ m)‖
  have ha (m) : 0 ≤ a m := by unfold a modeWeight; positivity
  have haK (m) : ENNReal.ofReal (a m) ≤ ENNReal.ofReal K * ∫⁻ p, k m p * f p := by
    unfold a
    rw [he m, ENNReal.ofReal_mul (by unfold modeWeight; positivity)]
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _))).trans ?_
    rw [ofReal_integral_norm_eq_lintegral_enorm (hi m),
      ← lintegral_const_mul'' _ (hi m).enorm.aemeasurable,
      ← lintegral_const_mul'' _ (f := fun p ↦ k m p * f p) ((hkm m).aemeasurable.mul hf)]
    apply lintegral_mono
    intro p
    dsimp only
    rw [enorm_mul, enorm_mul, ← ofReal_norm (Complex.ofReal _), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hbound := ENNReal.ofReal_le_ofReal (hk p m).1
    rw [ENNReal.ofReal_mul (by unfold modeWeight; positivity),
      ENNReal.ofReal_mul (by unfold modeWeight; positivity), ENNReal.ofReal_mul hK.le] at hbound
    calc
      _ = (ENNReal.ofReal (modeWeight s m) * ENNReal.ofReal ((1 + ‖p‖ ^ 2) ^ (s / 2)) *
          ENNReal.ofReal ‖(𝓕 θ) (hsLocWindowFrequency j m - p)‖) * f p := by
        rw [SchwartzMap.fourier_coe, show (θ : Plane → ℂ) = fun x ↦ (χ x : ℂ) by rfl, ofReal_norm]
        dsimp only [f, W]
        ac_rfl
      _ ≤ _ := by simpa only [k, mul_assoc] using mul_le_mul' hbound (le_refl (f p))
  have hsum : (∑ m ∈ T, ∫⁻ p, k m p * f p ^ 2) ≤
      ENNReal.ofReal B * ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← hnorm, ← lintegral_const_mul'' _ (hf.pow_const _),
      ← lintegral_finsetSum' T (f := fun m p ↦ k m p * f p ^ 2)
        (fun m _ ↦ (hkm m).aemeasurable.mul (hf.pow_const _))]
    apply lintegral_mono
    intro p
    have hnonneg (m : ℤ × ℤ) : 0 ≤ hsLocKernelEnvelope (p - hsLocWindowFrequency j m) := by
      unfold hsLocKernelEnvelope
      positivity
    simp only [← Finset.sum_mul, k, ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hnonneg m)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hb p T)) le_rfl
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ sq_nonneg (a m))]
  calc
    _ ≤ ∑ m ∈ T, (ENNReal.ofReal K ^ 2 * ENNReal.ofReal J) *
        ∫⁻ p, k m p * f p ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      rw [ENNReal.ofReal_pow (ha m) 2, ← hmass m, mul_assoc]
      exact (pow_le_pow_left' (haK m) 2).trans
        (by rw [mul_pow]; exact mul_le_mul' le_rfl (sq_lintegral_le volume _ _ (hkm m).aemeasurable hf))
    _ ≤ (ENNReal.ofReal K ^ 2 * ENNReal.ofReal J) *
        (ENNReal.ofReal B * ENNReal.ofReal (‖v‖ ^ 2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl hsum
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hK.le 2]
      simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal K ^ 2))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 J))
          (le_refl (ENNReal.ofReal B * ENNReal.ofReal (‖v‖ ^ 2))))

end

end

end TiltedIsing.V2
