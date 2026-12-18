-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentCellPoisson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Cumulant and cutoff estimates for the proof of Theorem 5.58 [`thm:dimer-height-gff`] -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform SchwartzMap Topology
open TiltedIsing.Impl.Probability TiltedIsing.Impl.Transfer TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The diagonally repeated mixed edge-source cumulant is the scalar cumulant. -/
theorem packet10_mixedCumulant_const_eq (ν : StationaryErgodicLozengeLaw)
    (a : EdgeSourceProfiles) (k : ℕ+) (m : ℕ) :
    packet10EdgeSourceMixedCumulant ν (fun _ : Fin m => a) k =
      realCumulant ν.measure (packet10EdgeSourceObservable ν a k) m := by
  classical
  unfold packet10EdgeSourceMixedCumulant realCumulant cumulantPolynomial
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

/-- Forces all higher scalar cumulants of the edge-source observable to vanish. -/
theorem packet10_edgeSourceHigherCumulant_tendsto_zero
    (ν : StationaryErgodicLozengeLaw) (hcard : Packet10AnnularEdgeSourceCumulantAt ν)
    (a : EdgeSourceProfiles) (m : ℕ) (hm : 3 ≤ m) (ε R : ℝ) (S : ℕ × ℕ → ℝ)
    (ha : Packet10UniformAnnularEdgeProfiles ε R S (fun _ : Fin m => a)) :
    Tendsto (fun k : ℕ+ => realCumulant ν.measure (packet10EdgeSourceObservable ν a k) m)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hcard m hm ε R S
  have hk : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlim : Tendsto (fun k : ℕ+ => C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))) atTop
      (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num)).comp hk)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm (fun k => ?_) hlim
  rw [Real.norm_eq_abs, ← packet10_mixedCumulant_const_eq]
  exact hC _ ha k

/-- The Fourier energy density of a zero-mean Schwartz test is integrable. -/
theorem packet10_fourierEnergy_integrable
    (A : Plane ≃ₗ[ℝ] Plane) (f : 𝓢(Plane, ℂ)) (hzero : f 0 = 0) :
    Integrable (fun p : Plane => ‖f p‖ ^ 2 / ‖A p‖ ^ 2) := by
  let U : Plane ≃L[ℝ] Plane := A.toContinuousLinearEquiv
  let D := ‖U.symm.toContinuousLinearMap‖
  let E : Plane → ℝ := fun p => ‖f p‖ ^ 2 / ‖A p‖ ^ 2
  have hA (p : Plane) : ‖p‖ ≤ D * ‖A p‖ := by
    have h := U.symm.toContinuousLinearMap.le_opNorm (U p)
    rw [ContinuousLinearEquiv.coe_coe, U.symm_apply_apply] at h
    exact h
  have hmeas : Measurable E := by
    have hAc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
    exact (f.continuous.norm.measurable.pow_const 2).div (hAc.norm.measurable.pow_const 2)
  let L := SchwartzMap.seminorm ℂ 0 1 f
  let M := SchwartzMap.seminorm ℂ 0 0 f
  have hlocal (p : Plane) : E p ≤ (L * D) ^ 2 := by
    by_cases hp : p = 0
    · simp [hp, E]
      positivity
    have hAp : 0 < ‖A p‖ := norm_pos_iff.mpr (fun hz => hp (A.injective (by simpa using hz)))
    have hb : ‖f p‖ ≤ (L * D) * ‖A p‖ :=
      (logKernelSchwartz_vanishes_linearly f hzero p).trans
        (by simpa [L, mul_assoc] using mul_le_mul_of_nonneg_left (hA p) (show 0 ≤ L by positivity))
    apply (div_le_iff₀ (sq_pos_of_pos hAp)).2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hfar (p : Plane) (hp : 1 ≤ ‖p‖) : E p ≤ (M * D ^ 2) * ‖f p‖ := by
    have hAp : 0 < ‖A p‖ := by
      by_contra hn
      have h := hA p
      have hz : ‖A p‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
      rw [hz, mul_zero] at h
      linarith
    have hDs := pow_le_pow_left₀ zero_le_one (hp.trans (hA p)) 2
    rw [one_pow, mul_pow] at hDs
    have hf : ‖f p‖ ≤ M := by
      simpa [M] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 0 p
    apply (div_le_iff₀ (sq_pos_of_pos hAp)).2
    calc
      ‖f p‖ ^ 2 ≤ M * ‖f p‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ ≤ (M * ‖f p‖) * (D ^ 2 * ‖A p‖ ^ 2) := by
        conv_lhs => rw [← mul_one (M * ‖f p‖)]
        exact mul_le_mul_of_nonneg_left hDs (by dsimp [M]; positivity)
      _ = (M * D ^ 2) * ‖f p‖ * ‖A p‖ ^ 2 := by ring
  let K := Metric.closedBall (0 : Plane) 1
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hiK : IntegrableOn E K := by
    apply IntegrableOn.of_bound (isCompact_closedBall (0 : Plane) 1).measure_lt_top
      hmeas.aestronglyMeasurable ((L * D) ^ 2)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [E]; positivity)]
    exact hlocal p
  have hiKc : IntegrableOn E Kᶜ := by
    apply Integrable.mono
      ((f.integrable.norm.const_mul (M * D ^ 2)).integrableOn (s := Kᶜ))
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hK.compl] with p hp
    have hp' : 1 < ‖p‖ := by
      simpa [K, Metric.mem_closedBall, not_le] using (show p ∉ K from hp)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [E]; positivity)]
    exact (hfar p hp'.le).trans (le_abs_self _)
  simpa only [IntegrableOn, union_compl_self, Measure.restrict_univ] using hiK.union hiKc

/-- The spectral error after cutting off a zero-mean test converges to zero in covariance.
The integrable majorant is the uncut Fourier energy. -/
theorem packet10_annularCutoff_fourierEnergy
    (A : Plane ≃ₗ[ℝ] Plane) (f : 𝓢(Plane, ℂ)) (hzero : f 0 = 0)
    (χ : ℕ → Plane → ℝ) (hχ : ∀ n, Measurable (χ n))
    (hχrange : ∀ n p, χ n p ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ p : Plane, (1 - χ n p) ^ 2 * (‖f p‖ ^ 2 / ‖A p‖ ^ 2))
      atTop (𝓝 0) := by
  let E : Plane → ℝ := fun p => ‖f p‖ ^ 2 / ‖A p‖ ^ 2
  have hi : Integrable E := packet10_fourierEnergy_integrable A f hzero
  have hAc : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have hmeas : Measurable E :=
    (f.continuous.norm.measurable.pow_const 2).div (hAc.norm.measurable.pow_const 2)
  suffices Tendsto (fun n => ∫ p : Plane, (1 - χ n p) ^ 2 * E p) atTop
      (𝓝 (∫ _p : Plane, (0 : ℝ))) by simpa [E] using this
  refine tendsto_integral_of_dominated_convergence E ?_ hi ?_ ?_
  · intro n
    exact (((measurable_const.sub (hχ n)).pow_const 2).mul hmeas).aestronglyMeasurable
  · intro n
    filter_upwards with p
    have hr := hχrange n p
    have hnonneg : 0 ≤ E p := by dsimp [E]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg)]
    simpa using mul_le_mul_of_nonneg_right
      (show (1 - χ n p) ^ 2 ≤ 1 by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]) hnonneg
  · filter_upwards with p
    by_cases hp : p = 0
    · simp [hp, E]
    · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hχlim p hp)).pow 2
      simpa using h.mul_const (E p)

private theorem testSpectrum_sub (F G : 𝓢(Plane, ℝ)) :
    packet10TestSpectrum (F - G) = packet10TestSpectrum F - packet10TestSpectrum G := by
  unfold packet10TestSpectrum
  simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub]

/-- The double-limit covariance error for smooth annular truncations of a real zero-mean test. -/
theorem packet10_cutoff_meanSquare_limsup_of_spectrum
    (ν : StationaryErgodicLozengeLaw) (A : Plane ≃ₗ[ℝ] Plane)
    (hcov : Packet10HeightCovarianceAt ν A) (F : 𝓢(Plane, ℝ)) (Fcut : ℕ → 𝓢(Plane, ℝ))
    (hF : (∫ p, F p) = 0) (χ : ℕ → Plane → ℝ)
    (hχ : ∀ n, Measurable (χ n)) (hχrange : ∀ n p, χ n p ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1))
    (hcut : ∀ n p, packet10TestSpectrum (Fcut n) p = (χ n p : ℂ) * packet10TestSpectrum F p) :
    Tendsto (fun n => Filter.limsup (fun k : ℕ+ => ∫ h,
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
        (⇑(F - Fcut n : 𝓢(Plane, ℝ))) h ^ 2 ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop)
      atTop (𝓝 0) := by
  rcases hcov with ⟨aStar, Ld, _, _, htested, _⟩
  have hF₀ : packet10TestSpectrum F 0 = 0 := by
    rw [packet10TestSpectrum_apply, logKernelFourierTransform_zero, hF, Complex.ofReal_zero]
  have hFcut₀ (n : ℕ) : (∫ p, Fcut n p) = 0 := by
    have h := hcut n 0
    rw [hF₀, mul_zero, packet10TestSpectrum_apply, logKernelFourierTransform_zero] at h
    exact Complex.ofReal_eq_zero.mp h
  let D (n : ℕ) := F - Fcut n
  have hD (n : ℕ) : (∫ p, D n p) = 0 := by
    change (∫ p, F p - Fcut n p) = 0
    rw [integral_sub F.integrable (Fcut n).integrable, hF, hFcut₀, sub_zero]
  have hd (n : ℕ) (p : Plane) : logKernelFourierTransform (D n) p =
      ((1 - χ n p : ℝ) : ℂ) * packet10TestSpectrum F p := by
    rw [← packet10TestSpectrum_apply]
    change packet10TestSpectrum (F - Fcut n) p = _
    rw [testSpectrum_sub, sub_apply, hcut, Complex.ofReal_sub, Complex.ofReal_one,
      sub_mul, one_mul]
  let E (n : ℕ) (p : Plane) :=
    (1 - χ n p) ^ 2 * (‖packet10TestSpectrum F p‖ ^ 2 / ‖A p‖ ^ 2)
  have hpoint (n : ℕ) (p : Plane) :
      logKernelFourierTransform (D n) p * conj (logKernelFourierTransform (D n) p) /
        (‖A p‖ ^ 2 : ℝ) = (E n p : ℂ) := by
    rw [hd, map_mul, Complex.conj_ofReal]
    dsimp only [E]
    push_cast
    rw [show (((1 : ℂ) - (χ n p : ℂ)) * packet10TestSpectrum F p) *
        (((1 : ℂ) - (χ n p : ℂ)) * conj (packet10TestSpectrum F p)) =
        (1 - (χ n p : ℂ)) ^ 2 *
          (packet10TestSpectrum F p * conj (packet10TestSpectrum F p)) by ring]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_div_assoc]
    push_cast
    rfl
  have hV (n : ℕ) : diagonalHeightFourierCovariance aStar A (D n) (D n) =
      ((aStar * (∫ p, E n p) / ((2 * Real.pi) ^ 2) : ℝ) : ℂ) := by
    unfold diagonalHeightFourierCovariance
    simp_rw [hpoint]
    rw [integral_complex_ofReal]
    push_cast
    rfl
  have hlim (n : ℕ) := (htested (D n) (D n) (hD n) (hD n)).2
  have hlim' (n : ℕ) :
      Tendsto (fun k : ℕ+ => ∫ h, TiltedIsing.testPairing
        (hmsosDiagonalHeightLaw ν : Measure _) k (⇑(D n)) h ^ 2
          ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop
        (𝓝 (aStar * (∫ p, E n p) / ((2 * Real.pi) ^ 2))) := by
    have h := (Complex.continuous_re.tendsto _).comp (hlim n)
    simpa only [hV, Function.comp_def, Complex.ofReal_re, pow_two] using h
  simp_rw [show ∀ n : ℕ, (F - Fcut n : 𝓢(Plane, ℝ)) = D n from fun _ => rfl,
    fun n => (hlim' n).limsup_eq]
  have hE := packet10_annularCutoff_fourierEnergy A (packet10TestSpectrum F) hF₀ χ hχ hχrange hχlim
  convert (tendsto_const_nhds.mul hE).div_const ((2 * Real.pi) ^ 2) using 1
  simp

end TiltedIsing.Impl.RG.Weak51
