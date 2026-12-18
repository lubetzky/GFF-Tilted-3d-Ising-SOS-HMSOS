-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
import Mathlib.Tactic
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgFourierCovariance

/-! # Borel representative of the scalar height spectrum

The finite-test identity in eq. (5.76) [`eq:height-spectral-test`] determines a density only
up to null sets on the momentum square.
-/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped BigOperators

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Height" => (ℤ × ℤ → ℤ)

private theorem measurableSet_heightSpectralSquare : MeasurableSet heightSpectralSquare := by
  have he : heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} := by
    ext p
    simp [heightSpectralSquare]
  rw [he]
  exact (isClosed_iInter fun i : Fin 2 =>
    isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet

private theorem aemeasurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hs : CenteredHeightScalarSpectralIdentity μ density) :
    AEMeasurable density (volume.restrict heightSpectralSquare) := by
  let d (i : Fin 2) (p : Plane) := 2 * (1 - Real.cos (p i))
  have hd (i : Fin 2) : Measurable (d i) :=
    measurable_const.mul (measurable_const.sub (Real.continuous_cos.measurable.comp
      (PiLp.continuous_apply 2 _ i).measurable))
  have h₀ := (centeredHeightIncrementVariance_of_scalarSpectralDensity hs (1, 0)).2.1
  have h₁ := (centeredHeightIncrementVariance_of_scalarSpectralDensity hs (0, 1)).2.1
  have ha (i : Fin 2) :
      AEMeasurable (fun p => d i p * density p) (volume.restrict heightSpectralSquare) := by
    fin_cases i
    · simpa [d, heightTestAngle] using h₀.aestronglyMeasurable.aemeasurable
    · simpa [d, heightTestAngle] using h₁.aestronglyMeasurable.aemeasurable
  have hn : ∀ᵐ p : Plane ∂volume.restrict heightSpectralSquare, p ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  refine (((ha 0).add (ha 1)).div ((hd 0).add (hd 1)).aemeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_heightSpectralSquare, hn] with p hp hp₀
  have hp' : ∀ i, d i p = 0 → p i = 0 := by
    intro i hi
    have hcoord := abs_le.mp (hp i)
    have hpi := Real.pi_pos
    apply (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hcoord.1])
      (by linarith [hcoord.2])).mp
    dsimp [d] at hi
    linarith
  have hz : d 0 p + d 1 p ≠ 0 := by
    intro hz
    have hnon (i : Fin 2) : 0 ≤ d i p := by dsimp [d]; linarith [Real.cos_le_one (p i)]
    apply hp₀
    ext i
    fin_cases i
    · exact hp' 0 (by linarith [hnon 0, hnon 1])
    · exact hp' 1 (by linarith [hnon 0, hnon 1])
  change (d 0 p * density p + d 1 p * density p) / (d 0 p + d 1 p) = density p
  rw [← add_mul, mul_div_cancel_left₀ _ hz]

/-- The two coordinate-increment tests recover a Borel density on the
momentum square. Clipping the representative preserves the pointwise
asymptotic estimate and the a.e. value in every spectral integral. -/
theorem exists_borel_scalarSpectralDensity_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD) :
    ∃ d : Plane → ℝ, Measurable d ∧
      d =ᵐ[volume.restrict heightSpectralSquare] density ∧
      CenteredHeightScalarSpectralDensity μ d aStar AD := by
  classical
  obtain ⟨ε, r, C, hε, hr, hC, hbound⟩ := hs.asymptotic
  let ha := aemeasurable_scalarSpectralDensity hs.identity
  let lead (p : Plane) : ℝ := aStar / ‖AD p‖ ^ 2
  let err (p : Plane) : ℝ := C * ‖p‖ ^ (-2 + ε)
  let near : Set Plane := {p | 0 < ‖p‖ ∧ ‖p‖ < r}
  let punctured : Set Plane := heightSpectralSquare \ {0}
  let d : Plane → ℝ := punctured.indicator (fun p =>
    max 0 (if p ∈ near then max (lead p - err p) (min (lead p + err p) (ha.mk density p))
      else ha.mk density p))
  have hnear : MeasurableSet near :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hl : Measurable lead := measurable_const.div
    (AD.toContinuousLinearEquiv.continuous.norm.measurable.pow_const 2)
  have he : Measurable err := measurable_const.mul (continuous_norm.measurable.pow_const _)
  have hpunctured : MeasurableSet punctured :=
    measurableSet_heightSpectralSquare.diff (measurableSet_singleton 0)
  have hm : Measurable d := (measurable_const.max
    (((hl.sub he).max ((hl.add he).min ha.measurable_mk)).piecewise hnear ha.measurable_mk
      : Measurable (near.piecewise _ _))).indicator hpunctured
  have hnon (p : Plane) : 0 ≤ lead p := div_nonneg hs.amplitude_pos.le (sq_nonneg _)
  have herr (p : Plane) : 0 ≤ err p := mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hae : d =ᵐ[volume.restrict heightSpectralSquare] density := by
    have hn : ∀ᵐ p : Plane ∂volume.restrict heightSpectralSquare, p ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_restrict_mem measurableSet_heightSpectralSquare, hn, ha.ae_eq_mk]
      with p hp hp₀ heq
    have hpp : p ∈ punctured := ⟨hp, hp₀⟩
    rw [show d p = max 0 (if p ∈ near then
      max (lead p - err p) (min (lead p + err p) (ha.mk density p))
      else ha.mk density p) by simp [d, hpp], ← heq]
    split_ifs with hn
    · obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound p hp hn.1 hn.2)
      change -err p ≤ density p - lead p at hlo
      change density p - lead p ≤ err p at hhi
      rw [min_eq_right (by linarith : density p ≤ lead p + err p),
        max_eq_right (by linarith : lead p - err p ≤ density p)]
      exact max_eq_right (hs.nonneg p hp)
    · exact max_eq_right (hs.nonneg p hp)
  refine ⟨d, hm, hae, hs.amplitude_pos, ?_, ?_, ?_, ?_⟩
  · intro p _
    by_cases hp : p ∈ punctured
    · simp only [d, Set.indicator_of_mem hp]
      exact le_max_left _ _
    · simp [d, hp]
  · intro ρ hρ
    exact (hs.integrableAway ρ hρ).congr
      (hae.filter_mono (ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl))).symm
  · refine ⟨ε, r, C, hε, hr, hC, fun p hp hp₀ hpr => ?_⟩
    change |d p - lead p| ≤ err p
    have hpn : p ∈ near := ⟨hp₀, hpr⟩
    have hpp : p ∈ punctured := ⟨hp, (norm_pos_iff.mp hp₀)⟩
    simp only [d, Set.indicator_of_mem hpp, ite_eq_left hpn]
    rw [abs_le]
    constructor
    · linarith [le_max_right (0 : ℝ)
        (max (lead p - err p) (min (lead p + err p) (ha.mk density p))),
        le_max_left (lead p - err p) (min (lead p + err p) (ha.mk density p))]
    · have hb : max 0 (max (lead p - err p)
          (min (lead p + err p) (ha.mk density p))) ≤ lead p + err p :=
        max_le (add_nonneg (hnon p) (herr p)) (max_le (by linarith [herr p]) (min_le_left _ _))
      linarith
  · intro A w hw
    obtain ⟨hi, hint, hvar⟩ := hs.identity A w hw
    have hmul : (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * d p)
        =ᵐ[volume.restrict heightSpectralSquare]
          (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * density p) :=
      hae.mono fun _ hp => congrArg (_ * ·) hp
    exact ⟨hi, hint.congr hmul.symm, hvar.trans (by rw [integral_congr_ae hmul])⟩

/-- The uniform logarithmic variance at the same amplitude and dispersion
as the scalar spectral identity (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem coefficientRgLogHeightVariance_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hLd : HmsosInverseTranspose AD Ld)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0) :
    CoefficientRgLogHeightVariance μ aStar AD Ld := by
  obtain ⟨_, hm, _, hd⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  exact coefficientRgLogHeightVariance_of_measurable_scalarSpectralDensity hd hm hLd hpin

/-- The mixed covariance of the actual smooth cell tests, with the
Fourier multiplier of Corollary 5.57 [`cor:height-covariance-limit`]. -/
theorem cellTestCovariance_tendsto_fourier_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD Ld : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hLd : HmsosInverseTranspose AD Ld)
    (F G : HmsosSmoothTest) (hF : ∫ u, F.1 u = 0) (hG : ∫ u, G.1 u = 0) :
    Tendsto (fun k : ℕ+ => ((∫ h, TiltedIsing.testPairing (μ : Measure Height) k F.1 h *
      TiltedIsing.testPairing (μ : Measure Height) k G.1 h ∂(μ : Measure Height)) : ℂ)) atTop
      (𝓝 (diagonalHeightFourierCovariance aStar AD F.1 G.1)) := by
  obtain ⟨_, hm, _, hd⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  exact cellTestCovariance_tendsto_fourier_of_measurable_scalarSpectralDensity hd hm hLd F G hF hG

/-- Both moment conclusions at the same inverse transpose of the input
dispersion (Corollary 5.57 [`cor:height-covariance-limit`]). -/
theorem coefficientRgHeightMoments_of_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hpin : ∀ᵐ h ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 h = 0) :
    ∃ Ld : Plane ≃ₗ[ℝ] Plane, HmsosInverseTranspose AD Ld ∧
      CoefficientRgLogHeightVariance μ aStar AD Ld ∧
      HmsosDiagonalCovarianceParameters μ aStar AD Ld := by
  obtain ⟨_, hm, _, hd⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  exact coefficientRgHeightMoments_of_measurable_scalarSpectralDensity hd hm hpin

end
end TiltedIsing.Impl.Height
end
