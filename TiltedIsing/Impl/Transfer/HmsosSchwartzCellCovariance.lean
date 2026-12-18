-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSchwartzCellVariance
public import TiltedIsing.Impl.Transfer.HmsosLeafScalarBorel
import TiltedIsing.Impl.Height.LogKernelIntegrability
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic

/-! # Limiting covariance for Schwartz cell tests

The scalar identity and its punctured asymptotic are used at one law and
one dispersion. The leading multiplier is rescaled in two dimensions,
and the integrable spectral remainder vanishes (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Transfer
open scoped SchwartzMap FourierTransform ComplexConjugate

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Height" => (ℤ × ℤ → ℤ)

private theorem tendsto_schwartzCell_integral_of_integrable_spectralRemainder
    (F : 𝓢(Plane, ℝ))
    (hF₀ : ∫ u, F u = 0) (R : Plane → ℝ) (hR : IntegrableOn R heightSpectralSquare) :
    Tendsto (fun k : ℕ+ => ∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * R p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := heightTestFourier_schwartz_bound F hF₀
  have hF : Integrable F volume := F.integrable
  have hkm : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop
  have hb' (k : ℕ+) (p : Plane) (hp : p ∈ heightSpectralSquare) :
      ‖heightTestFourier k F p‖ ≤ C * (1 + ((k : ℕ) : ℝ) * ‖p‖)⁻¹ :=
    (hb k p hp).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have ht : Tendsto
      (fun k : ℕ+ => ∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * R p)
      atTop (𝓝 (∫ _ in heightSpectralSquare, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun p => C ^ 2 * ‖R p‖)
    · exact Eventually.of_forall fun k =>
        ((continuous_heightTestFourier_of_integrable k hF).norm.pow 2).aestronglyMeasurable.mul
          hR.aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet] with p hp
      have hinv : (1 + ((k : ℕ) : ℝ) * ‖p‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hC.le).mpr
          ((hb' k p hp).trans (mul_le_of_le_one_right hC.le hinv))) (norm_nonneg _)
    · exact hR.norm.const_mul _
    · have hne : ∀ᵐ p : Plane ∂volume.restrict heightSpectralSquare, p ≠ 0 :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet, hne] with p hp hp₀
      have hlarge : Tendsto (fun k : ℕ+ => 1 + ((k : ℕ) : ℝ) * ‖p‖) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (hkm.atTop_mul_const (norm_pos_iff.mpr hp₀))
      have hsmall : Tendsto (fun k : ℕ+ => ‖heightTestFourier k F p‖) atTop (𝓝 0) := by
        apply squeeze_zero (fun _ => norm_nonneg _) (fun k => hb' k p hp)
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlarge) (a := C)
      simpa using (hsmall.pow 2).mul_const (R p)
  simpa using ht

private theorem tendsto_schwartzCell_leadingIntegral (F : 𝓢(Plane, ℝ))
    (hF₀ : ∫ u, F u = 0)
    (aStar : ℝ) (ha : 0 ≤ aStar) (AD : Plane ≃ₗ[ℝ] Plane)
    (r : ℝ) (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    Tendsto (fun k : ℕ+ => ∫ p in Metric.ball (0 : Plane) r,
      ‖heightTestFourier k F p‖ ^ 2 * (aStar / ‖AD p‖ ^ 2)) atTop
      (𝓝 (∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * (aStar / ‖AD q‖ ^ 2))) := by
  let kR (k : ℕ+) : ℝ := ((k : ℕ) : ℝ)
  have hk (k : ℕ+) : 0 < kR k := by
    dsimp [kR]
    exact_mod_cast k.property
  let N := ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hN (q : Plane) : ‖q‖ ≤ N * ‖AD q‖ := norm_le_inverseDispersion_norm AD q
  have hN₀ : 0 ≤ N := norm_nonneg _
  obtain ⟨C, hC, hb⟩ := heightTestFourier_schwartz_bound F hF₀
  have hF : Integrable F volume := F.integrable
  let D (q : Plane) : ℝ := aStar / ‖AD q‖ ^ 2
  have hDm : Measurable D := measurable_const.div
    (AD.toContinuousLinearEquiv.continuous.norm.measurable.pow_const 2)
  let P (k : ℕ+) (q : Plane) : Plane := (kR k)⁻¹ • q
  let B := Metric.ball (0 : Plane) r
  let W (k : ℕ+) (q : Plane) : ℝ := ‖heightTestFourier k F (P k q)‖
  let K (k : ℕ+) (q : Plane) : ℝ :=
    {v | P k v ∈ B}.indicator (fun v => W k v ^ 2 * D v) q
  have hKmem (k : ℕ+) (q : Plane) (hq : P k q ∈ B) : K k q = W k q ^ 2 * D q :=
    Set.indicator_of_mem (s := {v | P k v ∈ B}) (a := q) hq _
  have hKnot (k : ℕ+) (q : Plane) (hq : P k q ∉ B) : K k q = 0 :=
    Set.indicator_of_notMem (s := {v | P k v ∈ B}) (a := q) hq _
  let H : Plane → ℝ := (Metric.closedBall 0 1).indicator (fun _ => 1)
  let E (q : Plane) : ℝ := (1 + ‖q‖) ^ (-(4 : ℝ))
  have hE : Integrable E volume := integrable_one_add_norm (r := 4) (by norm_num)
  have hH : Integrable H volume :=
    integrable_indicator_iff Metric.isClosed_closedBall.measurableSet |>.mpr
      (integrableOn_const (C := (1 : ℝ)) (measure_closedBall_lt_top (μ := volume)).ne)
  let M := 4 * aStar * (C * N) ^ 2
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) ha) (sq_nonneg _)
  have hbound (k : ℕ+) (q : Plane) : ‖K k q‖ ≤ M * (H q + E q) := by
    have hE₀ : 0 ≤ E q := Real.rpow_nonneg (by positivity) _
    by_cases hq : P k q ∈ B
    · have hp : P k q ∈ heightSpectralSquare := by
        intro i
        have hh : ‖P k q‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hq
        exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le (P k q) i).trans
          (hh.le.trans hrπ)
      have hh : kR k * ‖P k q‖ = ‖q‖ := by
        simp [P, norm_smul, abs_of_nonneg (hk k).le, (hk k).ne']
      have hW : W k q ≤ C * min ‖q‖ (1 + ‖q‖)⁻¹ := by
        have h := hb k (P k q) hp
        change W k q ≤ C * min (kR k * ‖P k q‖) (1 + kR k * ‖P k q‖)⁻¹ at h
        simpa only [hh] using h
      rw [show K k q = W k q ^ 2 * D q by exact hKmem k q hq,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg (W k q)) (div_nonneg ha (sq_nonneg ‖AD q‖)))]
      by_cases hsmall : q ∈ Metric.closedBall (0 : Plane) 1
      · have hW' : W k q ≤ (C * N) * ‖AD q‖ := by
          calc
            W k q ≤ C * ‖q‖ := hW.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
            _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN q) hC.le
        have hW₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le hN₀)
          (norm_nonneg _))).2 hW'
        have hbound₀ : W k q ^ 2 * D q ≤ M := by
          apply (mul_le_mul_of_nonneg_right hW₂ (by positivity : 0 ≤ D q)).trans
          by_cases hz : ‖AD q‖ = 0
          · simp [D, hz, hM]
          · calc
              (C * N * ‖AD q‖) ^ 2 * D q = aStar * (C * N) ^ 2 := by
                dsimp [D]
                field_simp
              _ ≤ M := by
                dsimp [M]
                linarith [mul_nonneg ha (sq_nonneg (C * N))]
        rw [show H q = 1 by simp [H, hsmall]]
        exact hbound₀.trans (le_mul_of_one_le_right hM (by linarith))
      · have hlarge : 1 ≤ ‖q‖ := by
          have : ¬ ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsmall
          linarith
        have hW' := hW.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
        have hQ : 1 + ‖q‖ ≤ 2 * N * ‖AD q‖ := by
          linarith [hN q]
        have hpos : 0 < ‖AD q‖ := by
          by_contra! hn
          rw [le_antisymm hn (norm_nonneg _), mul_zero] at hQ
          linarith [norm_nonneg q]
        have hD : D q ≤ (4 * aStar * N ^ 2) * ((1 + ‖q‖)⁻¹) ^ 2 := by
          dsimp [D]
          rw [inv_pow, ← div_eq_mul_inv]
          apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)).mpr
          have hh := (sq_le_sq₀ (by positivity) (by positivity)).mpr hQ
          calc
            _ ≤ aStar * (2 * N * ‖AD q‖) ^ 2 := mul_le_mul_of_nonneg_left hh ha
            _ = _ := by ring
        rw [show H q = 0 by simp [H, hsmall], zero_add]
        calc
          _ ≤ (C * (1 + ‖q‖)⁻¹) ^ 2 *
              ((4 * aStar * N ^ 2) * ((1 + ‖q‖)⁻¹) ^ 2) :=
            mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hW') hD
              (by positivity) (by positivity)
          _ = M * E q := by
            have hEeq : E q = ((1 + ‖q‖)⁻¹) ^ (4 : ℕ) := by
              dsimp [E]
              rw [Real.rpow_neg (by positivity), inv_pow]
              congr 1
              exact (Real.rpow_natCast _ 4)
            rw [hEeq]
            dsimp [M]
            ring
    · have hH₀ : 0 ≤ H q := by
        dsimp [H]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) q
      rw [hKnot k q hq, norm_zero]
      exact mul_nonneg hM (add_nonneg hH₀ hE₀)
  have hkinv : Tendsto (fun k => (kR k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_PNat_val_atTop_atTop)
  have hlim (q : Plane) :
      Tendsto (fun k => K k q) atTop
        (𝓝 (‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
    have hp : Tendsto (P · q) atTop (𝓝 (0 : Plane)) := by
      simpa only [P, zero_smul] using hkinv.smul_const q
    have ht : Tendsto (fun k => W k q ^ 2 * D q) atTop
        (𝓝 (‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
      simpa [W, P, kR, logKernelFourierTransform_neg] using
        (((tendsto_heightTestFourier_rescaled F hF q).norm.pow 2).mul_const (D q))
    apply ht.congr'
    filter_upwards [hp.eventually (Metric.ball_mem_nhds 0 hr)] with k hq
    exact (hKmem k q hq).symm
  have hchange (k : ℕ+) :
      (∫ p in B, ‖heightTestFourier k F p‖ ^ 2 * D p) = ∫ q, K k q := by
    let J (p : Plane) := B.indicator (fun q => ‖heightTestFourier k F q‖ ^ 2 * D q) p
    have hJ (q : Plane) : J (P k q) = (kR k) ^ 2 * K k q := by
      by_cases hq : P k q ∈ B
      · have he : D (P k q) = (kR k) ^ 2 * D q := by
          have hn : ‖AD (P k q)‖ = (kR k)⁻¹ * ‖AD q‖ := by
            simp [P, norm_smul, abs_of_nonneg (hk k).le]
          dsimp only [D]
          rw [hn, mul_pow, inv_pow, mul_comm ((kR k) ^ 2)⁻¹,
            div_mul_eq_div_div, div_inv_eq_mul, mul_comm]
        rw [hKmem k q hq]
        dsimp only [J]
        rw [Set.indicator_of_mem hq, he]
        dsimp [W]
        ring
      · rw [hKnot k q hq, mul_zero]
        exact Set.indicator_of_notMem hq _
    have ht := Measure.integral_comp_inv_smul (volume : Measure Plane) J (kR k)
    change (∫ q, J (P k q)) = |kR k ^ Module.finrank ℝ Plane| * ∫ q, J q at ht
    have hdim : Module.finrank ℝ Plane = 2 := by simp
    rw [hdim, abs_of_nonneg (sq_nonneg _)] at ht
    simp_rw [hJ, integral_const_mul] at ht
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    exact (mul_left_cancel₀ (sq_pos_of_pos (hk k)).ne' ht).symm
  have hdct : Tendsto (fun k : ℕ+ => ∫ q, K k q) atTop
      (𝓝 (∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * D q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => M * (H q + E q))
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ae_of_all _ (hbound k))
        ((hH.add hE).const_mul M) (ae_of_all _ hlim)
    have hc : Continuous (P k) := by dsimp [P]; fun_prop
    have hm : MeasurableSet {q | P k q ∈ B} :=
      Metric.isOpen_ball.measurableSet.preimage hc.measurable
    exact ((((continuous_heightTestFourier_of_integrable k hF).comp
      hc).norm.pow 2).measurable.mul hDm).indicator hm
      |>.aestronglyMeasurable
  exact hdct.congr fun k => (hchange k).symm

private theorem tendsto_schwartzCellVariance_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (F : 𝓢(Plane, ℝ))
    (hF₀ : ∫ u, F u = 0) :
    Tendsto (fun k : ℕ+ =>
      ∫ h, (TiltedIsing.testPairing (μ : Measure Height) k F h) ^ 2 ∂(μ : Measure Height))
      atTop (𝓝 ((∫ q, ‖logKernelFourierTransform F q‖ ^ 2 * (aStar / ‖AD q‖ ^ 2)) /
        (2 * Real.pi) ^ 2)) := by
  obtain ⟨r, hr, hrπ, hR⟩ := integrableOn_scalarDensity_sub_leading_of_scalarSpectralDensity hs hm
  let B := Metric.ball (0 : Plane) r
  let D (p : Plane) : ℝ := aStar / ‖AD p‖ ^ 2
  let R (p : Plane) : ℝ := density p - B.indicator D p
  let W (k : ℕ+) (p : Plane) : ℝ := ‖heightTestFourier k F p‖ ^ 2
  have hF : Integrable F volume := F.integrable
  have hball : B ⊆ heightSpectralSquare := by
    intro p hp i
    have hpr : ‖p‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    exact ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le p i).trans (hpr.le.trans hrπ)
  obtain ⟨C, hC, hb⟩ := heightTestFourier_schwartz_bound F hF₀
  have ht := (tendsto_schwartzCell_integral_of_integrable_spectralRemainder F hF₀ R hR).add
    (tendsto_schwartzCell_leadingIntegral F hF₀ aStar hs.amplitude_pos.le AD r hr hrπ)
  rw [zero_add] at ht
  apply (ht.div_const ((2 * Real.pi) ^ 2)).congr
  intro k
  have htest := schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hm k F hF₀
  rw [htest.2.2.1]
  congr 1
  have hWbound (p : Plane) (hp : p ∈ heightSpectralSquare) : ‖W k p‖ ≤ C ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (norm_nonneg _) hC.le).mpr
    refine (hb k p hp).trans ?_
    apply mul_le_of_le_one_right hC.le
    exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have hWR : IntegrableOn (fun p => W k p * R p) heightSpectralSquare :=
    hR.bdd_mul ((continuous_heightTestFourier_of_integrable k hF).norm.pow 2).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet] with p hp; exact hWbound p hp)
  have hWD : IntegrableOn (fun p => W k p * B.indicator D p) heightSpectralSquare := by
    convert htest.2.1.sub hWR using 1
    funext p
    simp only [Pi.sub_apply]
    dsimp [W, R]
    ring
  have hL :
      (∫ p in heightSpectralSquare, W k p * B.indicator D p) =
        ∫ p in B, W k p * D p := by
    have he (p : Plane) : W k p * B.indicator D p =
        B.indicator (fun q => W k q * D q) p := by simp [Set.indicator]
    simp_rw [he]
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hball]
  rw [← hL, ← integral_add hWR hWD]
  apply integral_congr_ae
  filter_upwards with p
  dsimp [R, W]
  ring

/-- The continuum Fourier integral of a real Schwartz test, in the source
normalization of eq. (5.82) [`eq:height-covariance-limit`], is itself Schwartz. -/
private def schwartzSourceFourier (F : 𝓢(Plane, ℝ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane))
      (Units.mk0 ((2 * Real.pi)⁻¹) (by positivity)))
    (𝓕 (F.postcompCLM Complex.ofRealCLM))

private theorem schwartzSourceFourier_apply (F : 𝓢(Plane, ℝ)) (p : Plane) :
    schwartzSourceFourier F p = logKernelFourierTransform F p := by
  rw [logKernelFourierTransform_eq_mathlib]
  rfl

private theorem schwartz_fourierProduct_integrable (AD : Plane ≃ₗ[ℝ] Plane)
    (F G : 𝓢(Plane, ℝ)) (hF₀ : ∫ u, F u = 0) (hG₀ : ∫ u, G u = 0) :
    Integrable (fun p => logKernelFourierTransform F p *
      conj (logKernelFourierTransform G p) / (‖AD p‖ ^ 2 : ℝ)) := by
  let f := schwartzSourceFourier F
  let g := schwartzSourceFourier G
  have hf (p : Plane) : f p = logKernelFourierTransform F p := schwartzSourceFourier_apply F p
  have hg (p : Plane) : g p = logKernelFourierTransform G p := schwartzSourceFourier_apply G p
  have hf₀ : f 0 = 0 := by rw [hf, logKernelFourierTransform_zero, hF₀, Complex.ofReal_zero]
  have hg₀ : g 0 = 0 := by rw [hg, logKernelFourierTransform_zero, hG₀, Complex.ofReal_zero]
  let N := ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  apply ((logKernelSchwartz_product_integrable f g hf₀ hg₀).norm.const_mul (N ^ 2)).mono'
  · simp_rw [← hf, ← hg]
    apply Measurable.aestronglyMeasurable
    have hAD : Continuous (fun p : Plane => AD p) := AD.toContinuousLinearEquiv.continuous
    exact (f.continuous.measurable.mul (Complex.continuous_conj.comp g.continuous).measurable).div
      (Complex.continuous_ofReal.comp (hAD.norm.pow 2)).measurable
  · filter_upwards with p
    simp only [← hf, ← hg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_inv, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
    by_cases hp : p = 0
    · simp [hp]
    rw [mul_left_comm (N ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg (f p)) (norm_nonneg (conj (g p))))
    have hnorm := (sq_le_sq₀ (norm_nonneg p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (norm_le_inverseDispersion_norm AD p)
    have hpos : 0 < ‖AD p‖ :=
      norm_pos_iff.mpr (fun h => hp (AD.injective (h.trans AD.map_zero.symm)))
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos (norm_pos_iff.mpr hp))).mpr
    simpa only [one_mul, mul_pow] using hnorm

theorem schwartz_fourierEnergy_integrable (AD : Plane ≃ₗ[ℝ] Plane)
    (F : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0) :
    Integrable (fun p => ‖logKernelFourierTransform F p‖ ^ 2 / ‖AD p‖ ^ 2) := by
  have hi := (schwartz_fourierProduct_integrable AD F F hF hF).norm
  have he (p : Plane) :
      ‖logKernelFourierTransform F p *
        conj (logKernelFourierTransform F p) / (‖AD p‖ ^ 2 : ℝ)‖ =
      ‖logKernelFourierTransform F p‖ ^ 2 / ‖AD p‖ ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    rw [pow_two (‖logKernelFourierTransform F p‖)]
  simpa only [he] using hi

private theorem schwartz_integral_sub (F G : 𝓢(Plane, ℝ)) :
    (∫ u, (F - G : 𝓢(Plane, ℝ)) u) = (∫ u, F u) - (∫ u, G u) := by
  simp only [sub_apply]
  exact integral_sub F.integrable G.integrable

theorem logKernelFourierTransform_sub_of_integrable {F G : Plane → ℝ}
    (hF : Integrable F) (hG : Integrable G) (p : Plane) :
    logKernelFourierTransform (F - G) p =
      logKernelFourierTransform F p - logKernelFourierTransform G p := by
  let P (x : Plane) := Complex.exp (-↑(inner ℝ p x) * Complex.I)
  have hP : Continuous P := by unfold P; fun_prop
  have hb (J : Plane → ℝ) (hJ : Integrable J) :
      Integrable (fun x => P x * (J x : ℂ)) :=
    hJ.ofReal.bdd_mul (c := 1) hP.aestronglyMeasurable
      (ae_of_all _ fun x => by simp [P, Complex.norm_exp, Complex.mul_re])
  unfold logKernelFourierTransform
  simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  exact integral_sub (hb F hF) (hb G hG)

private theorem diagonalFourier_of_variance (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane)
    (F : Plane → ℝ) :
    diagonalHeightFourierCovariance aStar AD F F =
      (((∫ p, ‖logKernelFourierTransform F p‖ ^ 2 * (aStar / ‖AD p‖ ^ 2)) /
        (2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  have h (p : Plane) : logKernelFourierTransform F p * conj (logKernelFourierTransform F p) /
      (‖AD p‖ ^ 2 : ℝ) = (‖logKernelFourierTransform F p‖ ^ 2 / ‖AD p‖ ^ 2 : ℝ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
  unfold diagonalHeightFourierCovariance
  simp only [h, integral_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  ring

private theorem diagonalFourier_sub (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane)
    (F G : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0) (hG : ∫ u, G u = 0) :
    diagonalHeightFourierCovariance aStar AD F F +
        diagonalHeightFourierCovariance aStar AD G G -
        diagonalHeightFourierCovariance aStar AD (F - G : 𝓢(Plane, ℝ)) (F - G : 𝓢(Plane, ℝ)) =
      2 * diagonalHeightFourierCovariance aStar AD F G := by
  let I (J K : 𝓢(Plane, ℝ)) (p : Plane) : ℂ :=
    logKernelFourierTransform J p * conj (logKernelFourierTransform K p) / (‖AD p‖ ^ 2 : ℝ)
  have hi (J K : 𝓢(Plane, ℝ)) (hJ : ∫ u, J u = 0) (hK : ∫ u, K u = 0) :
      Integrable (I J K) := schwartz_fourierProduct_integrable AD J K hJ hK
  have hfg : (∫ u, (F - G : 𝓢(Plane, ℝ)) u) = 0 := by rw [schwartz_integral_sub, hF, hG, sub_zero]
  have hflip (p : Plane) : I G F p = I F G (-p) := by
    simp [I, logKernelFourierTransform_neg, mul_comm]
  have he (p : Plane) :
      I F F p + I G G p - I (F - G) (F - G) p = I F G p + I G F p := by
    have hb : logKernelFourierTransform (F - G : 𝓢(Plane, ℝ)) p =
        logKernelFourierTransform F p - logKernelFourierTransform G p :=
      logKernelFourierTransform_sub_of_integrable F.integrable G.integrable p
    simp only [I, hb, map_sub]
    ring
  have hI : (∫ p, I F F p) + (∫ p, I G G p) - (∫ p, I (F - G) (F - G) p) =
      (∫ p, I F G p) + ∫ p, I G F p := by
    have hsub := integral_sub ((hi F F hF hF).add (hi G G hG hG)) (hi _ _ hfg hfg)
    simp only [Pi.add_apply] at hsub
    rw [← integral_add (hi F F hF hF) (hi G G hG hG), ← hsub,
      ← integral_add (hi F G hF hG) (hi G F hG hF)]
    exact integral_congr_ae (ae_of_all _ he)
  have hp : (∫ p, I G F p) = ∫ p, I F G p := by
    simp_rw [hflip]
    exact integral_neg_eq_self (I F G) volume
  unfold diagonalHeightFourierCovariance
  change aStar * (∫ p, I F F p) / _ + aStar * (∫ p, I G G p) / _ -
    aStar * (∫ p, I (F - G) (F - G) p) / _ = 2 * (aStar * (∫ p, I F G p) / _)
  rw [← add_div, ← sub_div, ← mul_add, ← mul_sub, hI, hp]
  ring

/-- The scalar covariance limit for real, integral-zero Schwartz cell tests
on the original law and with the same symbol `‖AD p‖²`
( statement 6, the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem schwartzCellTestCovariance_tendsto_fourier_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (F G : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0) (hG : ∫ u, G u = 0) :
    Tendsto (fun k : ℕ+ => Complex.ofReal (∫ h, TiltedIsing.testPairing (μ : Measure Height) k F h *
      TiltedIsing.testPairing (μ : Measure Height) k G h ∂(μ : Measure Height))) atTop
      (𝓝 (diagonalHeightFourierCovariance aStar AD F G)) := by
  obtain ⟨_, hm, _, hs'⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  have hD : (∫ u, (F - G : 𝓢(Plane, ℝ)) u) = 0 := by rw [schwartz_integral_sub, hF, hG, sub_zero]
  let X (k : ℕ+) (J : 𝓢(Plane, ℝ)) := TiltedIsing.testPairing (μ : Measure Height) k J
  have hv (J : 𝓢(Plane, ℝ)) (hJ : ∫ u, J u = 0) :
      Tendsto (fun k : ℕ+ => Complex.ofReal (∫ h, X k J h ^ 2 ∂(μ : Measure Height)))
        atTop (𝓝 (diagonalHeightFourierCovariance aStar AD J J)) := by
    rw [diagonalFourier_of_variance]
    exact (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_schwartzCellVariance_of_measurable_scalarSpectralDensity hs' hm J hJ)
  have ht := ((hv F hF).add (hv G hG)).sub (hv (F - G) hD)
  rw [diagonalFourier_sub aStar AD F G hF hG] at ht
  have hc : Continuous (fun z : ℂ => z / 2) := by fun_prop
  have hh := (hc.tendsto _).comp ht
  have htwo (z : ℂ) : 2 * z / 2 = z := by ring
  simp only [htwo] at hh
  apply hh.congr
  intro k
  have hmem (J : 𝓢(Plane, ℝ)) (hJ : ∫ u, J u = 0) : MemLp (X k J) 2 (μ : Measure Height) :=
    (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs' hm k J hJ).1
  have he :
      (∫ h, X k F h ^ 2 ∂(μ : Measure Height)) +
        (∫ h, X k G h ^ 2 ∂(μ : Measure Height)) -
        (∫ h, X k (F - G) h ^ 2 ∂(μ : Measure Height)) =
          2 * ∫ h, X k F h * X k G h ∂(μ : Measure Height) := by
    have hsub := integral_sub ((hmem F hF).integrable_sq.add (hmem G hG).integrable_sq)
      (hmem _ hD).integrable_sq
    simp only [Pi.add_apply] at hsub
    rw [← integral_add (hmem F hF).integrable_sq (hmem G hG).integrable_sq,
      ← hsub, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_testPairing_sub_of_measurable_scalarSpectralDensity hs' hm k F G hF hG]
      with h hx
    rw [show X k (F - G) h = X k F h - X k G h from hx]
    ring
  change (Complex.ofReal (∫ h, X k F h ^ 2 ∂(μ : Measure Height)) +
    Complex.ofReal (∫ h, X k G h ^ 2 ∂(μ : Measure Height)) -
    Complex.ofReal (∫ h, X k (F - G) h ^ 2 ∂(μ : Measure Height))) / 2 = _
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, he, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact htwo (Complex.ofReal (∫ h, X k F h * X k G h ∂(μ : Measure Height)))

/-- The exact limiting second moment of the error between two zero-integral
Schwartz tests, with the same law and dispersion as in the covariance theorem
(the proof of Theorem 5.58 [`thm:dimer-height-gff`]). -/
theorem tendsto_schwartzCellTest_sub_variance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (F G : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0) (hG : ∫ u, G u = 0) :
    Tendsto (fun k : ℕ+ => ∫ h, (TiltedIsing.testPairing (μ : Measure Height) k F h -
      TiltedIsing.testPairing (μ : Measure Height) k G h) ^ 2 ∂(μ : Measure Height)) atTop
      (𝓝 (aStar / (2 * Real.pi) ^ 2 * ∫ p,
        ‖logKernelFourierTransform F p - logKernelFourierTransform G p‖ ^ 2 / ‖AD p‖ ^ 2)) := by
  obtain ⟨_, hm, _, hs'⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  have hD : (∫ u, (F - G : 𝓢(Plane, ℝ)) u) = 0 := by rw [schwartz_integral_sub, hF, hG, sub_zero]
  have h := tendsto_schwartzCellVariance_of_measurable_scalarSpectralDensity hs' hm (F - G) hD
  have he (p : Plane) :
      ‖logKernelFourierTransform (F - G : 𝓢(Plane, ℝ)) p‖ ^ 2 * (aStar / ‖AD p‖ ^ 2) =
        aStar * (‖logKernelFourierTransform F p - logKernelFourierTransform G p‖ ^ 2 /
          ‖AD p‖ ^ 2) := by
    rw [show logKernelFourierTransform (F - G : 𝓢(Plane, ℝ)) p =
        logKernelFourierTransform F p - logKernelFourierTransform G p from
      logKernelFourierTransform_sub_of_integrable F.integrable G.integrable p]
    ring
  simp_rw [he, integral_const_mul] at h
  rw [mul_div_right_comm] at h
  apply h.congr
  intro k
  apply integral_congr_ae
  filter_upwards [ae_testPairing_sub_of_measurable_scalarSpectralDensity hs' hm k F G hF hG]
    with x hx
  rw [hx]

/-- The Fourier energy of the error tends to zero for the cutoff construction
of the proof of Theorem 5.58 [`thm:dimer-height-gff`]. The hypotheses allow any cutoffs in [0,1] tending
to one away from zero, with Fn given by their action on the Fourier transform. -/
theorem schwartz_fourierEnergy_cutoff_tendsto_zero
    (AD : Plane ≃ₗ[ℝ] Plane) (F : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0)
    (Fn : ℕ → 𝓢(Plane, ℝ)) (χ : ℕ → Plane → ℝ)
    (hχ : ∀ n p, χ n p ∈ Set.Icc (0 : ℝ) 1)
    (hχlim : ∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1))
    (hFn : ∀ n p, logKernelFourierTransform (Fn n) p =
      (χ n p : ℂ) * logKernelFourierTransform F p) :
    Tendsto (fun n => ∫ p, ‖logKernelFourierTransform F p -
      logKernelFourierTransform (Fn n) p‖ ^ 2 / ‖AD p‖ ^ 2) atTop (𝓝 0) := by
  let E (p : Plane) := ‖logKernelFourierTransform F p‖ ^ 2 / ‖AD p‖ ^ 2
  let Eₙ (n : ℕ) (p : Plane) := ‖logKernelFourierTransform F p -
    logKernelFourierTransform (Fn n) p‖ ^ 2 / ‖AD p‖ ^ 2
  have he (n : ℕ) (p : Plane) : Eₙ n p = (1 - χ n p) ^ 2 * E p := by
    have hf : logKernelFourierTransform F p - logKernelFourierTransform (Fn n) p =
        ((1 - χ n p : ℝ) : ℂ) * logKernelFourierTransform F p := by
      rw [hFn, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    dsimp [Eₙ, E]
    rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
  have hm (n : ℕ) : AEStronglyMeasurable (Eₙ n) volume := by
    have hf (J : 𝓢(Plane, ℝ)) : Continuous (logKernelFourierTransform J) := by
      rw [← funext (schwartzSourceFourier_apply J)]
      exact (schwartzSourceFourier J).continuous
    exact ((((hf F).sub (hf (Fn n))).norm.measurable.pow_const 2).div
      (AD.toContinuousLinearEquiv.continuous.norm.measurable.pow_const 2)).aestronglyMeasurable
  have hbound (n : ℕ) (p : Plane) : ‖Eₙ n p‖ ≤ E p := by
    have hE : 0 ≤ E p := by dsimp [E]; positivity
    have hn : 0 ≤ 1 - χ n p := sub_nonneg.mpr (hχ n p).2
    have hsq : (1 - χ n p) ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hn zero_le_one).mpr (by linarith [(hχ n p).1])
    rw [he, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hE)]
    exact mul_le_of_le_one_left hE hsq
  have hlim (p : Plane) : Tendsto (fun n => Eₙ n p) atTop (𝓝 0) := by
    by_cases hp : p = 0
    · subst p
      simp [Eₙ]
    · simp_rw [he]
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hχlim p hp)).pow 2).mul_const (E p)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence E
      (Eventually.of_forall hm) (Eventually.of_forall fun n => ae_of_all _ (hbound n))
      (schwartz_fourierEnergy_integrable AD F hF) (ae_of_all _ hlim)

/-- The double limit of the second-moment error for the annular Fourier
approximation of the proof of Theorem 5.58 [`thm:dimer-height-gff`] ( statement 6). -/
theorem tendsto_limsup_schwartzCellTest_cutoff_variance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (F : 𝓢(Plane, ℝ)) (hF : ∫ u, F u = 0)
    (Fn : ℕ → 𝓢(Plane, ℝ)) (χ : ℕ → Plane → ℝ)
    (hχ : ∀ n p, χ n p ∈ Set.Icc (0 : ℝ) 1)
    (hχlim : ∀ p ≠ 0, Tendsto (fun n => χ n p) atTop (𝓝 1))
    (hFn : ∀ n p, logKernelFourierTransform (Fn n) p =
      (χ n p : ℂ) * logKernelFourierTransform F p) :
    Tendsto (fun n => limsup (fun k : ℕ+ => ∫ h,
      (TiltedIsing.testPairing (μ : Measure Height) k F h -
        TiltedIsing.testPairing (μ : Measure Height) k (Fn n) h) ^ 2 ∂(μ : Measure Height))
      atTop) atTop (𝓝 0) := by
  have hz (n : ℕ) : ∫ u, Fn n u = 0 := by
    have he := hFn n (0 : Plane)
    rw [logKernelFourierTransform_zero, logKernelFourierTransform_zero, hF,
      Complex.ofReal_zero, mul_zero] at he
    exact_mod_cast he
  have h := (schwartz_fourierEnergy_cutoff_tendsto_zero AD F hF Fn χ hχ hχlim hFn).const_mul
    (aStar / (2 * Real.pi) ^ 2)
  simp only [mul_zero] at h
  exact h.congr fun n =>
    (tendsto_schwartzCellTest_sub_variance_of_scalarSpectralDensity hs F (Fn n) hF (hz n)).limsup_eq.symm

end
end TiltedIsing.Impl.Height
end
