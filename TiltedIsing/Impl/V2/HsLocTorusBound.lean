-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocInterfaces
import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.V2.HsLocTorusFourier
import all TiltedIsing.Impl.V2.HsLocTorusKernel
import all TiltedIsing.Impl.V2.HsLocTorusSchur

open MeasureTheory Set Function
open scoped ContDiff Distributions ENNReal FourierTransform SchwartzMap

namespace TiltedIsing.V2

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem synthesisWeight_growth (s : ℝ) :
    (synthesisWeight s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-s / 2)

private theorem synthesisWeight_complex_growth (s : ℝ) :
    (fun ξ : Plane ↦ (synthesisWeight s ξ : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (synthesisWeight_growth s)

private def weightedFourier (s : ℝ) (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (synthesisWeight s ξ : ℂ)) (𝓕 f)

private theorem weightedFourier_apply (s : ℝ) (f : 𝓢(Plane, ℂ)) (ξ : Plane) :
    weightedFourier s f ξ = (synthesisWeight s ξ : ℂ) * 𝓕 (f : Plane → ℂ) ξ := by
  rw [weightedFourier, SchwartzMap.smulLeftCLM_apply_apply
    (synthesisWeight_complex_growth s)]
  rfl

private def besselOfSchwartz (s : ℝ) (f : 𝓢(Plane, ℂ)) :
    BesselPotentialSpace Plane ℂ (-s) 2 where
  toDistr := f
  toLp := 𝓕⁻ ((weightedFourier s f).toLp 2)
  bessel_toDistr_eq_toLp := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.besselPotential]
    change TemperedDistribution.fourierMultiplierCLM ℂ
      (fun ξ : Plane ↦ (synthesisWeight s ξ : ℂ)) (f : 𝓢'(Plane, ℂ)) =
        𝓕⁻ ((weightedFourier s f : 𝓢(Plane, ℂ)) : 𝓢'(Plane, ℂ))
    rw [TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (synthesisWeight_complex_growth s), SchwartzMap.fourierMultiplierCLM_apply,
      TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq]
    rfl

private theorem norm_besselOfSchwartz (s : ℝ) (f : 𝓢(Plane, ℂ)) :
    ‖besselOfSchwartz s f‖ = ‖(weightedFourier s f).toLp 2‖ := by
  rw [← BesselPotentialSpace.norm_fourier_toLp_eq]
  change ‖𝓕 (𝓕⁻ ((weightedFourier s f).toLp 2))‖ = _
  rw [FourierTransform.fourier_fourierInv_eq]

private theorem exists_window_plateau {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (η : PlaneTest) :
    ∃ j : ℕ, ∀ x ∈ tsupport η, χ j x = 1 := by
  obtain ⟨B, hB⟩ := η.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt B
  exact ⟨j, fun x hx ↦ (hχ j).2.1 x fun i ↦
    ((PiLp.norm_apply_le x i).trans (hB x hx)).trans (by linarith)⟩

private def testProductSchwartz (η g : PlaneTest) : 𝓢(Plane, ℂ) := by
  have h : HasCompactSupport ((η : Plane → ℝ) * (g : Plane → ℝ)) :=
    η.hasCompactSupport.mul_right
  exact (h.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (η.contDiff.mul g.contDiff))

private def testWindowArray {s : ℝ} (hs : 0 ≤ s) {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) (j : ℕ) (g : PlaneTest) : ModeArray :=
  windowArray hs χ j (memLp_torusWindow hχ j g.continuous.measurable
    (continuous_boundedOnCompacts g.continuous))

private theorem synthesisKernel_coeff_mul (s : ℝ) (j : ℕ) (θ : 𝓢(Plane, ℂ))
    (ξ : Plane) (m : ℤ × ℤ) (z : ℂ) :
    synthesisKernel s j θ ξ m * ((modeWeight s m : ℂ) * z) =
      (synthesisWeight s ξ : ℂ) * ((period j ^ 2)⁻¹ •
        ((𝓕 θ) (ξ - windowFrequency (period j) m) * z)) := by
  have hm : (modeWeight s m : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < modeWeight s m by unfold modeWeight; positivity).ne'
  unfold synthesisKernel
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  generalize hθ : (𝓕 θ) (ξ - windowFrequency (period j) m) = q
  field_simp

private theorem hasSum_weightedWindow (s : ℝ) (j : ℕ) (θ u : 𝓢(Plane, ℂ))
    {b : Plane → ℂ} (hb : Continuous b)
    (hθ : support (θ : Plane → ℂ) ⊆ periodBox (period j))
    (hbs : support b ⊆ periodBox (period j))
    (hprod : (fun x ↦ θ x * b x) = (u : Plane → ℂ)) (ξ : Plane) :
    HasSum (fun m ↦ synthesisKernel s j θ ξ m *
      ((modeWeight s m : ℂ) * 𝓕 b (windowFrequency (period j) m))) (weightedFourier s u ξ) := by
  rw [weightedFourier_apply]
  have h := hasSum_windowFourier (period_pos j) θ.continuous hb hθ hbs ξ
  rw [hprod] at h
  refine (h.mul_left (synthesisWeight s ξ : ℂ)).congr_fun fun m ↦ ?_
  simpa only [SchwartzMap.fourier_coe] using
    synthesisKernel_coeff_mul s j θ ξ m (𝓕 b (windowFrequency (period j) m))

private theorem synthesisKernel_norm_measurable (s : ℝ) (j : ℕ) (θ : 𝓢(Plane, ℂ))
    (m : ℤ × ℤ) : Measurable fun ξ ↦ ‖synthesisKernel s j θ ξ m‖ := by
  have hw := (synthesisWeight_growth s).1.continuous
  have hθc := (𝓕 θ).continuous
  unfold synthesisKernel
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.mul hw).mul continuous_const) |>.mul
    (hθc.comp (continuous_id.sub continuous_const))).norm.measurable

private def synthesisCoeff (s : ℝ) (j : ℕ) (b : Plane → ℂ) (m : ℤ × ℤ) : ℂ :=
  (modeWeight s m : ℂ) * 𝓕 b (windowFrequency (period j) m)

private theorem norm_besselOfSchwartz_le_of_kernel (s : ℝ) (j : ℕ) (θ u : 𝓢(Plane, ℂ))
    {b : Plane → ℂ} (hb : Continuous b)
    (hθ : support (θ : Plane → ℂ) ⊆ periodBox (period j))
    (hbs : support b ⊆ periodBox (period j))
    (hprod : (fun x ↦ θ x * b x) = (u : Plane → ℂ))
    (R D N : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hrow : ∀ ξ (t : Finset (ℤ × ℤ)), ∑ m ∈ t, ‖synthesisKernel s j θ ξ m‖ ≤ R)
    (hcol : ∀ m, (∫⁻ ξ, ENNReal.ofReal ‖synthesisKernel s j θ ξ m‖) ≤ ENNReal.ofReal D)
    (ha : HasSum (fun m ↦ ‖synthesisCoeff s j b m‖ ^ 2) (N ^ 2)) :
    ‖besselOfSchwartz s u‖ ≤ Real.sqrt (R * D) * N := by
  rw [norm_besselOfSchwartz]
  exact norm_toLp_le_of_hasSum_kernel (weightedFourier s u) (synthesisCoeff s j b) N hN ha
    (synthesisKernel s j θ) (fun ξ m ↦ ‖synthesisKernel s j θ ξ m‖) (fun _ _ ↦ le_rfl)
    (synthesisKernel_norm_measurable s j θ) R D hR hD hrow hcol
    (hasSum_weightedWindow s j θ u hb hθ hbs hprod)

private def complexTest (η : PlaneTest) : 𝓢(Plane, ℂ) :=
  (η.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp η.contDiff)

private theorem complexTest_apply (η : PlaneTest) (x : Plane) :
    complexTest η x = (η x : ℂ) := rfl

private def windowedTest (χ : ℕ → Plane → ℝ) (j : ℕ) (g : PlaneTest) (x : Plane) : ℂ :=
  ((χ j x * g x : ℝ) : ℂ)

private theorem windowedTest_continuous {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) (g : PlaneTest) : Continuous (windowedTest χ j g) :=
  Complex.continuous_ofReal.comp ((hχ j).1.continuous.mul g.continuous)

private theorem support_windowedTest_subset {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) (g : PlaneTest) : support (windowedTest χ j g) ⊆ periodBox (period j) := by
  intro x hx
  apply tsupport_cutoff_subset_periodBox hχ j
  exact subset_tsupport _ (fun hz ↦ hx (by simp only [windowedTest, hz, zero_mul, Complex.ofReal_zero]))

private theorem complexTest_support_of_plateau {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) (η : PlaneTest) (hj : ∀ x ∈ tsupport η, χ j x = 1) :
    support (complexTest η : Plane → ℂ) ⊆ periodBox (period j) := by
  intro x hx
  apply tsupport_cutoff_subset_periodBox hχ j
  apply subset_tsupport
  have hη : x ∈ tsupport η :=
    subset_tsupport _ (fun hz ↦ hx (by rw [complexTest_apply, hz, Complex.ofReal_zero]))
  exact mem_support.mpr (by rw [hj x hη]; norm_num)

private theorem complexTest_mul_windowedTest_of_plateau (χ : ℕ → Plane → ℝ) (j : ℕ)
    (η g : PlaneTest) (hj : ∀ x ∈ tsupport η, χ j x = 1) :
    (fun x ↦ complexTest η x * windowedTest χ j g x) = (testProductSchwartz η g : Plane → ℂ) := by
  funext x
  change complexTest η x * windowedTest χ j g x = ((η x * g x : ℝ) : ℂ)
  rw [complexTest_apply, windowedTest, ← Complex.ofReal_mul]
  by_cases hx : x ∈ tsupport η
  · rw [hj x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]

private theorem hasSum_synthesisCoeff_sq (s : ℝ) (hs : 0 ≤ s)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) (g : PlaneTest) :
    HasSum (fun m ↦ ‖synthesisCoeff s j (windowedTest χ j g) m‖ ^ 2)
      (‖testWindowArray hs hχ j g‖ ^ 2) := by
  let h := memLp_torusWindow hχ j g.continuous.measurable (continuous_boundedOnCompacts g.continuous)
  have hsum := windowArray_norm_sq_eq_fourier hs hχ j h
  exact hsum.congr_fun fun m ↦ by
    rw [synthesisCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg s m)]
    rfl

/-- The global Sobolev estimate on a window whose plateau contains the localizer. -/
private theorem norm_testProduct_bessel_le_of_plateau (s : ℝ) (hs : 0 < s)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) (η : PlaneTest)
    (hj : ∀ x ∈ tsupport η, χ j x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneTest,
      ‖besselOfSchwartz s (testProductSchwartz η g)‖ ≤ C * ‖testWindowArray hs.le hχ j g‖ := by
  obtain ⟨R, D, hR, hD, hrow, hcol⟩ := synthesisKernel_row_col s hs j (complexTest η)
  refine ⟨1 + Real.sqrt (R * D), by positivity, fun g ↦ ?_⟩
  let N := ‖testWindowArray hs.le hχ j g‖
  have hnorm : ‖besselOfSchwartz s (testProductSchwartz η g)‖ ≤ Real.sqrt (R * D) * N :=
    norm_besselOfSchwartz_le_of_kernel s j (complexTest η) (testProductSchwartz η g)
      (windowedTest_continuous hχ j g) (complexTest_support_of_plateau hχ j η hj)
      (support_windowedTest_subset hχ j g) (complexTest_mul_windowedTest_of_plateau χ j η g hj)
      R D N hR hD (norm_nonneg _) hrow hcol (hasSum_synthesisCoeff_sq s hs.le hχ j g)
  exact hnorm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

private theorem testProductSchwartz_localizes (s : ℝ) (η g : PlaneTest) :
    IsTemperedLocalization (Distribution.ofFun ⊤ g volume ⊤) η
      (besselOfSchwartz s (testProductSchwartz η g)).toDistr := by
  intro φ ηφ Φ hηφ hΦ
  change (testProductSchwartz η g : 𝓢'(Plane, ℂ)) Φ = _
  rw [SchwartzMap.coe_apply, Distribution.ofFun_apply (Ω := ⊤) (φ := ηφ)
    (g.continuous.locallyIntegrable.locallyIntegrableOn Set.univ),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change Φ x • ((η x * g x : ℝ) : ℂ) = _
    simp [hΦ, hηφ, smul_eq_mul]
    ring

public section

/-- Each compactly supported real test localization is bounded in the global
negative Sobolev norm by one window array. -/
theorem hsLocS3Interface : HsLocS3Interface := by
  intro s hs χ hχ η
  obtain ⟨j, hj⟩ := exists_window_plateau hχ η
  obtain ⟨C, hC, hnorm⟩ := norm_testProduct_bessel_le_of_plateau s hs hχ j η hj
  refine ⟨j, C, hC, fun g ↦ ⟨testWindowArray hs.le hχ j g,
    besselOfSchwartz s (testProductSchwartz η g), ?_, testProductSchwartz_localizes s η g, hnorm g⟩⟩
  exact windowArray_apply hs.le hχ j _

end

end

end TiltedIsing.V2
