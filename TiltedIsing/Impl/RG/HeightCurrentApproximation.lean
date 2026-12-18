-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentCutoffs
public import TiltedIsing.Impl.RG.HeightCurrentGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # The characteristic-function argument for mean-square approximations -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem exp_phase_diff_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have he : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) *
        Complex.exp ((y : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul]
  have hone : ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hone, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Characteristic functions differ by a term controlled by the mean-square coupling error. -/
theorem packet10_charFun_sub_le_of_meanSquare {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hD : Integrable (fun x => (X x - Y x) ^ 2) P) (t b : ℝ) (hb : 0 < b) :
    ‖charFun (P.map X) t - charFun (P.map Y) t‖ ≤
      b + (t ^ 2 / (4 * b)) * ∫ x, (X x - Y x) ^ 2 ∂P := by
  let T (z : ℝ) := Complex.exp ((t : ℂ) * z * Complex.I)
  have hT : Continuous T := by dsimp [T]; fun_prop
  have hI (Z : Ω → ℝ) (hZ : Measurable Z) : Integrable (T ∘ Z) P := by
    apply Integrable.of_bound (hT.measurable.comp hZ).aestronglyMeasurable 1
    filter_upwards with x
    simp [T, Function.comp_apply, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  simp only [charFun_apply_real]
  change ‖(∫ x, T x ∂P.map X) - ∫ y, T y ∂P.map Y‖ ≤ _
  rw [integral_map hX.aemeasurable hT.aestronglyMeasurable,
    integral_map hY.aemeasurable hT.aestronglyMeasurable]
  change ‖(∫ x, (T ∘ X) x ∂P) - (∫ x, (T ∘ Y) x ∂P)‖ ≤ _
  rw [← integral_sub (hI X hX) (hI Y hY)]
  refine (norm_integral_le_integral_norm _).trans ?_
  let c := t ^ 2 / (4 * b)
  have hIc : Integrable (fun x => c * (X x - Y x) ^ 2) P := hD.const_mul c
  have hR : (∫ x, b + c * (X x - Y x) ^ 2 ∂P) =
      b + c * ∫ x, (X x - Y x) ^ 2 ∂P := by
    rw [integral_add (integrable_const b) hIc, integral_const, integral_const_mul]
    simp [Measure.real]
  change _ ≤ b + c * ∫ x, (X x - Y x) ^ 2 ∂P
  rw [← hR]
  apply integral_mono ((hI X hX).sub (hI Y hY)).norm ((integrable_const b).add hIc)
  intro x
  have ht (z : ℝ) : T z = Complex.exp (((t * z : ℝ) : ℂ) * Complex.I) := by simp [T]
  change ‖T (X x) - T (Y x)‖ ≤ b + c * (X x - Y x) ^ 2
  rw [ht, ht]
  refine (exp_phase_diff_le (t * X x) (t * Y x)).trans ?_
  rw [← mul_sub]
  have hpos : 0 < 4 * b := by positivity
  have hp : |t * (X x - Y x)| - b ≤ (t * (X x - Y x)) ^ 2 / (4 * b) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [sq_nonneg (|t * (X x - Y x)| - 2 * b),
      sq_abs (t * (X x - Y x))]
  dsimp only [c]
  rw [mul_pow] at hp
  linarith [show (t ^ 2 * (X x - Y x) ^ 2) / (4 * b) =
    t ^ 2 / (4 * b) * (X x - Y x) ^ 2 by ring]

/-- A sequence approximated by Gaussian limits in double-limit mean square has the limiting
Gaussian law, provided the variances of the approximating Gaussians converge. -/
theorem packet10_scalarLimit_of_meanSquareApproximants {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ+ → Ω → ℝ) (Y : ℕ → ℕ+ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hY : ∀ n k, Measurable (Y n k))
    (Vn : ℕ → ℝ≥0) (V : ℝ≥0) (hV : Tendsto Vn atTop (𝓝 V))
    (hgauss : ∀ n, TendstoInDistribution (Y n) atTop id (fun _ => P) (gaussianReal 0 (Vn n)))
    (E : ℕ → ℝ) (hE : Tendsto E atTop (𝓝 0))
    (hD : ∀ n k, Integrable (fun x => (X k x - Y n k x) ^ 2) P)
    (hDlim : ∀ n, Tendsto (fun k => ∫ x, (X k x - Y n k x) ^ 2 ∂P) atTop (𝓝 (E n))) :
    TendstoInDistribution X atTop id (fun _ => P) (gaussianReal 0 V) := by
  let e := OrderIso.pnatIsoNat
  let Q := gaussianReal 0 V
  have hchar (t : ℝ) :
      Tendsto (fun k => charFun (P.map (X k)) t) atTop (𝓝 (charFun Q t)) := by
    have happrox (n : ℕ) :
        Tendsto (fun k => charFun (P.map (Y n k)) t) atTop
          (𝓝 (charFun (gaussianReal 0 (Vn n)) t)) := by
      let hn := hgauss n
      have hnat : TendstoInDistribution (fun m => Y n (e.symm m)) atTop id (fun _ => P)
          (gaussianReal 0 (Vn n)) :=
        ⟨fun m => (hY n _).aemeasurable, measurable_id.aemeasurable,
          hn.tendsto.comp e.symm.tendsto_atTop⟩
      simpa only [Measure.map_id, Function.comp_def, OrderIso.symm_apply_apply] using
        (hnat.tendsto_charFun t).comp e.tendsto_atTop
    have hφ : Tendsto (fun n => charFun (gaussianReal 0 (Vn n)) t) atTop (𝓝 (charFun Q t)) := by
      simp only [Q, charFun_gaussianReal]
      have hc : Continuous (fun v : ℝ≥0 => ((v : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp NNReal.continuous_coe
      have he : Continuous (fun v : ℝ≥0 =>
        Complex.exp ((t : ℂ) * 0 * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
      exact (he.tendsto V).comp hV
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let b := δ / 8
    let c := t ^ 2 / (4 * b)
    have hb : 0 < b := by dsimp [b]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hsmall : ∀ᶠ n in atTop, E n < b / (c + 1) :=
      hE.eventually (Iio_mem_nhds (by positivity))
    have htarget : ∀ᶠ n in atTop, dist (charFun (gaussianReal 0 (Vn n)) t) (charFun Q t) < b :=
      (Metric.tendsto_nhds.mp hφ) b hb
    obtain ⟨n, hn, hnt⟩ := (hsmall.and htarget).exists
    have hfar : ∀ᶠ k in atTop, (∫ x, (X k x - Y n k x) ^ 2 ∂P) < b / (c + 1) :=
      (hDlim n).eventually (Iio_mem_nhds hn)
    filter_upwards [hfar, (Metric.tendsto_nhds.mp (happrox n)) b hb] with k hk hk'
    have hdiff := packet10_charFun_sub_le_of_meanSquare P (hX k) (hY n k) (hD n k) t b hb
    have hh : c * (∫ x, (X k x - Y n k x) ^ 2 ∂P) ≤ b := by
      refine (mul_le_mul_of_nonneg_left hk.le hc).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < c + 1)]
      linarith
    have h1 : dist (charFun (P.map (X k)) t) (charFun (P.map (Y n k)) t) ≤ b + b := by
      rw [dist_eq_norm]
      exact hdiff.trans (add_le_add_right hh b)
    linarith [show b = δ / 8 from rfl, dist_triangle (charFun (P.map (X k)) t) (charFun (P.map (Y n k)) t) (charFun Q t),
      dist_triangle (charFun (P.map (Y n k)) t) (charFun (gaussianReal 0 (Vn n)) t) (charFun Q t)]
  have hCharNat (t : ℝ) :
      Tendsto (fun n : ℕ => charFun (P.map (X (e.symm n))) t) atTop
        (𝓝 (charFun (Q.map id) t)) := by
    rw [Measure.map_id]
    exact (hchar t).comp e.symm.tendsto_atTop
  have hNat : TendstoInDistribution (fun n => X (e.symm n)) atTop id (fun _ => P) Q :=
    TendstoInDistribution.of_tendsto_charFun (fun n => (hX _).aemeasurable)
      measurable_id.aemeasurable hCharNat
  refine ⟨fun k => (hX k).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine (hNat.tendsto.comp e.tendsto_atTop).congr (fun k => ?_)
  apply Subtype.ext
  change P.map (X (e.symm (e k))) = P.map (X k)
  rw [OrderIso.symm_apply_apply]

open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped SchwartzMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Step (vi) for every real integral-zero Schwartz test. The same limiting second moment sets
the variance, including when it is zero. -/
theorem packet10_schwartzHeightGaussian_of_packets8_and9
    (ν : StationaryErgodicLozengeLaw) (AD : Plane ≃ₗ[ℝ] Plane)
    (hP8 : Packet10HeightCovarianceAt ν AD) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν)
    (F : 𝓢(Plane, ℝ)) (hF : (∫ u, F u) = 0) (V : ℝ)
    (hV : Tendsto (fun k : ℕ+ => ∫ h,
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h ^ 2
        ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop (𝓝 V)) :
    TendstoInDistribution (fun k : ℕ+ =>
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F) atTop id
      (fun _ => (hmsosDiagonalHeightLaw ν : Measure _)) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨χ, Fc, hχ, _, hχrange, hχlim, hcut, hAnn⟩ := packet10_exists_annularCutoffs F
  obtain ⟨aStar, Ld, hparams, hlog, htested, hm⟩ := hP8
  have hP8' : Packet10HeightCovarianceAt ν AD := ⟨aStar, Ld, hparams, hlog, htested, hm⟩
  let μ : Measure (Packet10Site → ℤ) := hmsosDiagonalHeightLaw ν
  let : IsProbabilityMeasure μ := (hmsosDiagonalHeightLaw ν).prop
  let X (G : 𝓢(Plane, ℝ)) (k : ℕ+) := TiltedIsing.testPairing μ k G
  let W (G : 𝓢(Plane, ℝ)) := (diagonalHeightFourierCovariance aStar AD G G).re
  have hX (G : 𝓢(Plane, ℝ)) (k : ℕ+) : Measurable (X G k) :=
    packet10_heightPairing_measurable μ k G
  have hM : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hmap : μ = ν.measure.map matchingHeight := ProbabilityMeasure.toMeasure_map _
  have hX₂ (G : 𝓢(Plane, ℝ)) (hG : (∫ u, G u) = 0) :
      Tendsto (fun k : ℕ+ => ∫ h, X G k h ^ 2 ∂μ) atTop (𝓝 (W G)) := by
    have h := (Complex.continuous_re.tendsto _).comp (htested G G hG hG).2
    simpa only [Function.comp_def, Complex.ofReal_re, pow_two, W, X, μ] using h
  have hVeq : W F = V := tendsto_nhds_unique (hX₂ F hF) hV
  have hF₀ : packet10TestSpectrum F 0 = 0 := by
    rw [packet10TestSpectrum_apply, logKernelFourierTransform_zero, hF, Complex.ofReal_zero]
  have hFc (n : ℕ) : (∫ u, Fc n u) = 0 := by
    have h := hcut n 0
    rw [hF₀, mul_zero, packet10TestSpectrum_apply, logKernelFourierTransform_zero] at h
    exact Complex.ofReal_eq_zero.mp h
  let D (n : ℕ) := F - Fc n
  have hD (n : ℕ) : (∫ u, D n u) = 0 := by
    change (∫ u, F u - Fc n u) = 0
    rw [integral_sub F.integrable (Fc n).integrable, hF, hFc n, sub_zero]
  have hd (n : ℕ) (k : ℕ+) : (fun h => X F k h - X (Fc n) k h) =ᵐ[μ] X (D n) k := by
    rw [hmap]
    apply (ae_map_iff hM.aemeasurable ?_).mpr
    · filter_upwards with M
      have h := packet10_testPairing_sum_smul_matching ν M k
        (![F, Fc n] : Fin 2 → 𝓢(Plane, ℝ)) (![1, -1] : Fin 2 → ℝ)
      simpa [X, D, Fin.sum_univ_two, sub_eq_add_neg] using h.symm
    · exact measurableSet_eq_fun ((hX F k).sub (hX (Fc n) k)) (hX (D n) k)
  have hInt (n : ℕ) (k : ℕ+) :
      Integrable (fun h => (X F k h - X (Fc n) k h) ^ 2) μ := by
    refine ((htested (D n) (D n) (hD n) (hD n)).1 k).congr ?_
    filter_upwards [hd n k] with h hh
    rw [hh, pow_two]
  have hDlim (n : ℕ) :
      Tendsto (fun k => ∫ h, (X F k h - X (Fc n) k h) ^ 2 ∂μ) atTop (𝓝 (W (D n))) :=
    (hX₂ (D n) (hD n)).congr fun k => integral_congr_ae (by
      filter_upwards [hd n k] with h hh
      rw [hh])
  have hE : Tendsto (fun n => W (D n)) atTop (𝓝 0) := by
    have h := packet10_cutoff_meanSquare_limsup_of_spectrum ν AD hP8' F Fc hF χ
      (fun n => (hχ n).continuous.measurable) hχrange hχlim hcut
    simpa only [(fun n => (hX₂ (D n) (hD n)).limsup_eq), D, X, μ] using h
  have hvar : Tendsto (fun n => (W (Fc n)).toNNReal) atTop (𝓝 V.toNNReal) := by
    rw [← hVeq]
    exact (continuous_real_toNNReal.tendsto _).comp
      (packet10_cutoff_variance_tendsto aStar AD F Fc hF χ
        (fun n => (hχ n).continuous.measurable) hχrange hχlim hcut)
  have hGauss (n : ℕ) : TendstoInDistribution (X (Fc n)) atTop id (fun _ => μ)
      (gaussianReal 0 (W (Fc n)).toNNReal) := by
    obtain ⟨ε, R, hε, hR, hs⟩ := hAnn n
    exact packet10_annularHeightGaussian_of_secondMoment_and_P9 ν hP9 (Fc n) hε hR hs
      (W (Fc n)) (hX₂ (Fc n) (hFc n))
  exact packet10_scalarLimit_of_meanSquareApproximants μ (X F) (fun n => X (Fc n))
    (hX F) (fun n => hX (Fc n)) (fun n => (W (Fc n)).toNNReal) V.toNNReal hvar hGauss
    (fun n => W (D n)) hE hInt hDlim

end TiltedIsing.Impl.RG.Weak51
