-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PhysicalLocalLimitStatement
import TiltedIsing.Impl.V2.PinnedWindowEnergyChartWeighted
import TiltedIsing.Impl.V2.PinnedModeScaling
import TiltedIsing.Impl.V2.LocalFieldTightBall
import TiltedIsing.Impl.V2.LocalFieldPolish
import all TiltedIsing.Impl.V2.LocalFieldFourier
import TiltedIsing.Impl.V2.CoordinateErrorRateConvergence
import all TiltedIsing.Impl.V2.CoordinateErrorRateWindow
import TiltedIsing.Impl.V2.PinnedModeFidi
import TiltedIsing.Impl.V2.LocalFieldRealization
import TiltedIsing.Impl.Probability.SeparatedIncrementHmsosMoment
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import all TiltedIsing.Impl.Transfer.HmsosCoefficientRgCovariance
import all TiltedIsing.Impl.Transfer.LiftMeanSlope
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCenteringBridge
import TiltedIsing.Impl.RG.HeightCurrentGaussian

/-! # Palm bounds for the chart term in the physical local limit -/

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.V2
open TiltedIsing.Impl.Height TiltedIsing.Impl.Probability
open TiltedIsing.Impl.RG.Weak51 (packet10_heightPairing_measurable)
open scoped ContDiff ENNReal

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mode" => ((ℤ × ℤ) × Bool)

private theorem palm_chart_windowEnergy (L : StationaryErgodicLozengeLaw)
    (μd : ProbabilityMeasure Height) (hμd : (μd : Measure Height) = L.measure.map matchingHeight)
    (σd : ℝ) (Ld A : Plane ≃ₗ[ℝ] Plane)
    (hvar : CoefficientRgLogHeightVariance μd (σd ^ 2) (LinearEquiv.refl ℝ Plane) Ld)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ x, ψ x = 1) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : ℕ+,
      (∫⁻ M, ∑' i : Mode, ENNReal.ofReal
        ((testPairing (μd : Measure Height) k (fun u => pinnedMode t ψ χ j i (A u))
          (matchingHeight M)) ^ 2) ∂(hmsosTransferPalmMeasure L)) ≤ C := by
  have heq : μd = hmsosDiagonalHeightLaw L :=
    Subtype.ext (hμd.trans (ProbabilityMeasure.toMeasure_map (hmsosLozengeProbabilityLaw L)).symm)
  have hroot := hmsosDiagonalHeightLaw_centered_root L
  have hstat := (hmsosDiagonalHeightLaw_stationaryBoundedGradient L).stationary
  rw [← heq] at hroot hstat
  obtain ⟨C, hC⟩ := pinnedWindowEnergy_chart_weighted μd σd Ld A hroot hstat
    hvar hψ hψc hψ1 hχ j t ht
  obtain ⟨hSquare, _⟩ := pinnedWindowEnergy_chart_le μd σd Ld A hroot hstat
    hvar hψ hψc hψ1 hχ j
  let ρ : ℝ≥0∞ := L.measure physicalPalmSection
  have hρ : ρ ≠ 0 := by
    dsimp [ρ]
    exact (ENNReal.toReal_pos_iff.mp (physicalPalmSection_measure_pos L boundedBirkhoffInput_holds)).1.ne'
  refine ⟨ρ⁻¹ * ENNReal.ofReal C, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hρ)
    ENNReal.ofReal_ne_top, fun k => ?_⟩
  let F (i : Mode) (h : Height) :=
    (testPairing (μd : Measure Height) k (fun u => pinnedMode t ψ χ j i (A u)) h) ^ 2
  have hFm (i : Mode) : Measurable (F i) :=
    (packet10_heightPairing_measurable _ _ _).pow_const 2
  have hFi (i : Mode) : Integrable (F i) (μd : Measure Height) := by
    convert (hSquare k i).const_mul (modeWeight t i.1 ^ 2) using 1
    funext h
    have he : (fun u => pinnedMode t ψ χ j i (A u)) =
        fun u => modeWeight t i.1 * pinnedMode 0 ψ χ j i (A u) := by
      funext u
      simp [pinnedMode, modeWeight]
    simp only [F, he, testPairing_const_mul, mul_pow]
  have hmatch : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable
  have hbound : (∫⁻ h, ∑' i, ENNReal.ofReal (F i h) ∂(μd : Measure Height)) ≤
      ENNReal.ofReal C := by
    rw [lintegral_tsum fun i => (hFm i).ennreal_ofReal.aemeasurable]
    calc
      _ = ∑' i, ENNReal.ofReal (∫ h, F i h ∂(μd : Measure Height)) := by
        congr with i
        exact (ofReal_integral_eq_lintegral_ofReal (hFi i) (Filter.Eventually.of_forall
          fun _ => sq_nonneg _)).symm
      _ = ENNReal.ofReal (∑' i, ∫ h, F i h ∂(μd : Measure Height)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) (hC k).1).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC k).2
  change (∫⁻ M, ∑' i, ENNReal.ofReal (F i (matchingHeight M)) ∂(hmsosTransferPalmMeasure L)) ≤ _
  rw [hmsosTransferPalmMeasure_eq_section, lintegral_smul_measure]
  have hfull : (∫⁻ M, ∑' i, ENNReal.ofReal (F i (matchingHeight M)) ∂L.measure) ≤
      ENNReal.ofReal C := by
    rw [← lintegral_map (Measurable.tsum fun i => (hFm i).ennreal_ofReal) hmatch, ← hμd]
    exact hbound
  rw [smul_eq_mul]
  exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hfull) _

private theorem diagonal_chart_freezing_bound (L : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (k : ℕ+) (u : Plane) :
    |coordinateChangeCenteredHeight L M
        (u 0 * ((k : ℕ) : ℝ), u 1 * ((k : ℕ) : ℝ)) -
      cellHeight (hmsosDiagonalHeightLaw L) k (matchingHeight M) u| ≤
      30 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1| := by
  let v : DiagonalPoint := (u 0 * ((k : ℕ) : ℝ), u 1 * ((k : ℕ) : ℝ))
  let z : DiagonalPoint := (↑⌊v.1⌋, ↑⌊v.2⌋)
  have hfloor (x : ℝ) : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  have h₀ : |v.1 - z.1| ≤ 1 := hfloor _
  have h₁ : |v.2 - z.2| ≤ 1 := hfloor _
  have hd := (periodDistance_comparison true v z).2
  change periodDistance true v z ≤ |v.1 - z.1| + |v.2 - z.2| at hd
  have hheight := (diagonalLiftHeight_lipschitz M v z).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  rw [cellHeight, centeredHeight_eq]
  change |coordinateChangeCenteredHeight L M v - quantitativeCoordinateChangeG L M z| ≤ _
  have he : coordinateChangeCenteredHeight L M v - quantitativeCoordinateChangeG L M z =
      (diagonalLiftHeight M v - diagonalLiftHeight M z) +
      lozengeOrientationDensity L 0 * (v.1 - z.1) +
      lozengeOrientationDensity L 1 * (v.2 - z.2) := by
    unfold coordinateChangeCenteredHeight quantitativeCoordinateChangeG coordinateChangeAlpha
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  apply add_le_add
  · apply add_le_add
    · linarith
    · exact mul_le_of_le_one_right (abs_nonneg _) h₀
  · exact mul_le_of_le_one_right (abs_nonneg _) h₁

private theorem pinned_windowEnergy_of_uniform_bound
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ x, ψ x = 1) (hψ₀ : ∀ x, 0 ≤ ψ x)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ R : ℝ, ∀ (f : Plane → ℝ), Measurable f → (∀ u, ‖f u‖ ≤ C) →
      (∑' i : Mode, ENNReal.ofReal ((∫ u, f u * pinnedMode t ψ χ j i u) ^ 2)) ≤
        ENNReal.ofReal R := by
  let ν := (volume : Measure Plane).restrict (periodBox (period j))
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (periodBox_subset_halfPeriodBox _)).trans_lt
      (isCompact_halfPeriodBox _).measure_lt_top⟩
  obtain ⟨D, hD⟩ := continuous_boundedOnCompacts (hχ j).1.continuous _
    (isCompact_halfPeriodBox (period j))
  refine ⟨(period j * max 0 D) ^ 2 * (ν.real Set.univ * (2 * C) ^ 2), ?_⟩
  intro f hf hfb
  let c := ∫ u, ψ u * f u
  let g := fun u => f u - c
  have hfn : BoundedOnCompacts f := fun _ _ => ⟨C, fun _ _ => hfb _⟩
  have hc : ‖c‖ ≤ C := by
    have h := norm_integral_le_of_norm_le ((hψ.integrable_of_hasCompactSupport (μ := volume) hψc).const_mul C)
      (f := fun u => ψ u * f u) (Filter.Eventually.of_forall fun u => by
        rw [norm_mul, Real.norm_eq_abs (ψ u), abs_of_nonneg (hψ₀ u)]
        simpa [mul_comm C (ψ u)] using mul_le_mul_of_nonneg_left (hfb u) (hψ₀ u))
    simpa [c, mul_comm _ C, integral_const_mul, hψ1] using h
  have hg : Measurable g := hf.sub_const c
  have hgb (u : Plane) : ‖g u‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans ((add_le_add (hfb u) hc).trans (by ring_nf; exact le_rfl))
  have hgn : BoundedOnCompacts g := fun _ _ => ⟨2 * C, fun _ _ => hgb _⟩
  let a := windowArraysOfFunction hχ ht hg hgn j
  have hcoef (i : Mode) : a i = ∫ u, f u * pinnedMode t ψ χ j i u := by
    rw [windowArraysOfFunction_apply]
    let W := windowMode χ j i
    let I := ∫ u, W u
    have hi : Integrable W := (continuous_windowMode hχ j i).integrable_of_hasCompactSupport
      (hasCompactSupport_windowMode hχ j i)
    have hW := integrable_mul_of_compact hf hfn (continuous_windowMode hχ j i)
      (hasCompactSupport_windowMode hχ j i)
    have hP := integrable_mul_of_compact hf hfn hψ hψc
    have he : (fun u => W u * g u) = fun u => W u * f u - c * W u := by
      funext u
      dsimp [g]
      ring
    have he' : (fun u => f u * pinnedMode t ψ χ j i u) =
        fun u => modeWeight t i.1 * (W u * f u - I * (ψ u * f u)) := by
      funext u
      unfold pinnedMode
      change f u * (modeWeight t i.1 * (W u - I * ψ u)) = _
      ring
    change modeWeight t i.1 * (∫ u, W u * g u) = _
    rw [he, he', integral_sub hW (hi.const_mul c), integral_const_mul,
      integral_const_mul, integral_sub hW (hP.const_mul I), integral_const_mul]
    change modeWeight t i.1 * (_ - c * I) = modeWeight t i.1 * (_ - I * c)
    rw [mul_comm c I]
  have hnorm := windowArray_norm_le ht hχ j hg hgn (le_max_left 0 D)
    (fun u hu => (hD u hu).trans (le_max_right 0 D))
  have hgLp : MemLp g 2 ν := memLp_periodBox hg hgn (period j)
  have hL2 : (eLpNorm g 2 ν).toReal ^ 2 ≤ ν.real Set.univ * (2 * C) ^ 2 := by
    rw [lpNorm_sq_eq_integral hgLp, ← smul_eq_mul, ← integral_const]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
      (Eventually.of_forall fun u => (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hgb u))
  have hsq : ‖a‖ ^ 2 ≤ (period j * max 0 D) ^ 2 * (ν.real Set.univ * (2 * C) ^ 2) := by
    calc
      _ ≤ (period j * max 0 D * (eLpNorm g 2 ν).toReal) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by
          exact mul_nonneg (mul_nonneg (period_pos j).le (le_max_left _ _)) ENNReal.toReal_nonneg)).2 hnorm
      _ = (period j * max 0 D) ^ 2 * (eLpNorm g 2 ν).toReal ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
  have hsum : Summable (fun i => a i ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have heq : ‖a‖ ^ 2 = ∑' i, a i ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp_rw [← hcoef]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum, ← heq]
  exact ENNReal.ofReal_le_ofReal hsq

private theorem chart_integral_eq (L : StationaryErgodicLozengeLaw)
    (A : Plane ≃ₗ[ℝ] Plane) (hA : HmsosPhysicalCoordinateMap L A)
    {q : Plane → ℝ} (hq : Measurable q) :
    (∫ u, q (A u)) = (lozengeOrientationDensity L 2)⁻¹ * ∫ u, q u := by
  let α := lozengeOrientationDensity L 0
  let β := lozengeOrientationDensity L 1
  let ρ := lozengeOrientationDensity L 2
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let Q : DiagonalPoint → ℝ := q ∘ e.symm
  have he (u : Plane) : e u = (u 0, u 1) := rfl
  have hcoord (v : DiagonalPoint) :
      e (A (e.symm v)) =
        ((1 - α) * v.1 + (-β) * v.2, (-α) * v.1 + (1 - β) * v.2) := by
    have h₀ : (e.symm v) 0 = v.1 := congrArg Prod.fst (e.apply_symm_apply v)
    have h₁ : (e.symm v) 1 = v.2 := congrArg Prod.snd (e.apply_symm_apply v)
    rw [he]
    apply Prod.ext
    · change A (e.symm v) 0 = _
      rw [hA, h₀, h₁]
      dsimp [α, β]
      ring
    · change A (e.symm v) 1 = _
      rw [hA, h₀, h₁]
      dsimp [α, β]
      ring
  have hdet : (1 - α) * (1 - β) - (-β) * (-α) = ρ := by
    dsimp [α, β, ρ]
    linarith [lozengeOrientationDensity_sum L]
  have hρ : 0 < ρ := L.density_positive 2
  change (∫ u, (q ∘ A) u) = ρ⁻¹ * ∫ u, q u
  rw [← coordinateChangeEuclideanProduct_measurePreserving.symm.integral_comp' (q ∘ A),
    ← coordinateChangeEuclideanProduct_measurePreserving.symm.integral_comp' q]
  change (∫ v, q (A (e.symm v))) = ρ⁻¹ * ∫ v, Q v
  have hfun (v : DiagonalPoint) : q (A (e.symm v)) =
      Q ((1 - α) * v.1 + (-β) * v.2, (-α) * v.1 + (1 - β) * v.2) := by
    rw [← hcoord]
    simp [Q]
  simp_rw [hfun]
  rw [plane_integral_linear Q (hq.comp e.symm.measurable) _ _ _ _ (hdet.trans_ne hρ.ne'),
    hdet, abs_of_nonneg (inv_nonneg.mpr hρ.le)]

private theorem physical_window_pairing_eq (L : StationaryErgodicLozengeLaw)
    (μd μφ : ProbabilityMeasure Height)
    (hμφ : (μφ : Measure Height) = (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (A : Plane ≃ₗ[ℝ] Plane) (hA : HmsosPhysicalCoordinateMap L A)
    (k : ℕ+) (M : PlaneHoneycombMatching) {f : Plane → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hD : Integrable (fun x => coordinateChangeErrorDensity L M k
      (coordinateChangeEuclideanProductMeasurableEquiv x) * f x)) :
    let ρ := lozengeOrientationDensity L 2
    let freeze := fun x : Plane =>
      let u := A.symm x
      ρ⁻¹ * (coordinateChangeCenteredHeight L M
        (u 0 * ((k : ℕ) : ℝ), u 1 * ((k : ℕ) : ℝ)) - cellHeight μd k (matchingHeight M) u)
    testPairing (μφ : Measure Height) k f (physicalPalmReferenceHeight M) =
      testPairing (μd : Measure Height) k (fun u => f (A u)) (matchingHeight M) +
      (∫ x, freeze x * f x) +
      ∫ x, coordinateChangeErrorDensity L M k
        (coordinateChangeEuclideanProductMeasurableEquiv x) * f x := by
  intro ρ freeze
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let d := cellHeight μd k (matchingHeight M)
  let p := cellHeight μφ k (physicalPalmReferenceHeight M)
  let q := fun x => ρ⁻¹ * d (A.symm x)
  let D := fun x => coordinateChangeErrorDensity L M k (e x)
  have hρ : 0 < ρ := L.density_positive 2
  have hAinv (x : Plane) (i : Fin 2) :
      (A.symm x) i = x i +
        (lozengeOrientationDensity L 0 / ρ * x 0 + lozengeOrientationDensity L 1 / ρ * x 1) := by
    let u := A.symm x
    let a := lozengeOrientationDensity L 0
    let b := lozengeOrientationDensity L 1
    let m := a * u 0 + b * u 1
    have heq (j : Fin 2) : x j = u j - m := by
      simpa only [u, LinearEquiv.apply_symm_apply] using hA u j
    have hsum : a + b + ρ = 1 := lozengeOrientationDensity_sum L
    have hm : a / ρ * x 0 + b / ρ * x 1 = m := by
      rw [heq 0, heq 1]
      field_simp [hρ.ne']
      dsimp [m]
      linear_combination -(a * u 0 + b * u 1) * hsum
    change u i = x i + (a / ρ * x 0 + b / ρ * x 1)
    rw [hm, heq i, sub_add_cancel]
  have hp (x : Plane) : p x = q x + freeze x + D x := by
    have hmean := coordinateChangePalmReferenceHeight_floorMeanProfile L
      (x 0 * ((k : ℕ) : ℝ), x 1 * ((k : ℕ) : ℝ))
    rw [coordinateChangePalmReferenceHeightMeasure_eq_hmsosTransferPalmMap, ← hμφ] at hmean
    dsimp [p, cellHeight, coefficientRgCenteredHeight, heightSpectralCellSite]
    rw [hmean]
    have he (x : Plane) : e x = (x 0, x 1) := rfl
    dsimp only [q, freeze, D, coordinateChangeErrorDensity]
    rw [he, hAinv x 0, hAinv x 1]
    have harg (i : Fin 2) :
        (x i + (lozengeOrientationDensity L 0 / ρ * x 0 +
          lozengeOrientationDensity L 1 / ρ * x 1)) * ((k : ℕ) : ℝ) =
          (k : ℝ) * x i + (lozengeOrientationDensity L 0 / ρ * ((k : ℝ) * x 0) +
            lozengeOrientationDensity L 1 / ρ * ((k : ℝ) * x 1)) := by ring
    rw [harg 0, harg 1]
    rw [mul_comm (k : ℝ) (x 0), mul_comm (k : ℝ) (x 1)]
    dsimp only [ρ]
    ring
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  let Ainv : Plane ≃L[ℝ] Plane := A.symm.toContinuousLinearEquiv
  have hAm : Measurable (A.symm : Plane → Plane) := Ainv.continuous.measurable
  have hqm : Measurable q := ((measurable_cellHeight μd k (matchingHeight M)).comp hAm).const_mul _
  have hqb : BoundedOnCompacts q := by
    intro K hK
    obtain ⟨C, _, hC⟩ := cellHeight_bounded_on_compact μd k (matchingHeight M) _
      (hK.image Ainv.continuous)
    exact ⟨‖ρ⁻¹‖ * C, fun x hx => by
      rw [show q x = ρ⁻¹ * d (A.symm x) from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨x, hx, rfl⟩) (norm_nonneg _)⟩
  have hqi : Integrable (fun x => q x * f x) := by
    simpa only [mul_comm] using integrable_mul_of_compact hqm hqb hf hfc
  have hpi := integrable_cellHeight_test μφ k (physicalPalmReferenceHeight M) f hfi hfc
  have hfri : Integrable (fun x => freeze x * f x) := by
    convert (hpi.sub hqi).sub hD using 1
    funext x
    change freeze x * f x = p x * f x - q x * f x - D x * f x
    rw [hp]
    ring
  have hchart : (∫ x, q x * f x) =
      testPairing (μd : Measure Height) k (fun u => f (A u)) (matchingHeight M) := by
    have h := chart_integral_eq L A hA (hqm.mul hf.measurable)
    change (∫ u, q (A u) * f (A u)) = ρ⁻¹ * ∫ u, q u * f u at h
    have he (u : Plane) : q (A u) * f (A u) = ρ⁻¹ * (d u * f (A u)) := by
      simp only [q, LinearEquiv.symm_apply_apply, mul_assoc]
    simp_rw [he, integral_const_mul] at h
    have hc := mul_left_cancel₀ (inv_ne_zero hρ.ne') h
    let Ac : Plane ≃L[ℝ] Plane := A.toContinuousLinearEquiv
    have hcont : Continuous (fun u => f (A u)) := hf.comp Ac.continuous
    have hcomp : HasCompactSupport (fun u => f (A u)) :=
      hfc.comp_homeomorph Ac.toHomeomorph
    rw [← hc]
    exact integral_cellHeight_test μd k (matchingHeight M) _
      (hcont.integrable_of_hasCompactSupport hcomp) hcomp
  rw [← integral_cellHeight_test μφ k (physicalPalmReferenceHeight M) f hfi hfc, ← hchart]
  change (∫ x, p x * f x) = _
  have he (x : Plane) : p x * f x = q x * f x + freeze x * f x + D x * f x := by
    rw [hp]
    ring
  simp_rw [he]
  have hdi : Integrable (fun x => D x * f x) := hD
  have hsum : Integrable (fun x => q x * f x + freeze x * f x) := hqi.add hfri
  calc
    _ = (∫ x, q x * f x + freeze x * f x) + ∫ x, D x * f x := integral_add hsum hdi
    _ = _ := by rw [integral_add hqi hfri]

private theorem window_tight_of_weighted_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (Y : ℕ+ → Ω → lp (fun _ : Mode => ℝ) 2)
    (hY : letI : MeasurableSpace (lp (fun _ : Mode => ℝ) 2) := borel _
      ∀ k, Measurable (Y k))
    (hTail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ k : ℕ+ in atTop,
      μ {w | ENNReal.ofReal R <
        ∑' i, ENNReal.ofReal (((Y k w) i / modeWeight r i.1) ^ 2)} ≤ ε) :
    letI : MeasurableSpace (lp (fun _ : Mode => ℝ) 2) := borel _
    IsTightMeasureSet (Set.range fun k => μ.map (Y k)) := by
  classical
  let : MeasurableSpace (lp (fun _ : Mode => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : Mode => ℝ) 2) := ⟨rfl⟩
  change IsTightMeasureSet (Set.range fun k => μ.map (Y k))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR⟩ := hTail ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hR
  let B : Set (lp (fun _ : Mode => ℝ) 2) :=
    {y | ∑' i, ENNReal.ofReal ((y i / modeWeight r i.1) ^ 2) ≤ ENNReal.ofReal R}
  have hB : IsCompact B := isCompact_weightedBall hr R
  have hinit (k : ℕ+) : ∃ K : Set (lp (fun _ : Mode => ℝ) 2),
      IsCompact K ∧ μ.map (Y k) Kᶜ ≤ ε := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ.map (Y k))) ε hε
    exact ⟨K, hK, h _ (Set.mem_singleton _)⟩
  choose K hK hbound using hinit
  have hfinite : (Set.Iio N).Finite := by
    apply (Set.finite_lt_nat (N : ℕ)).of_injOn (f := fun k : ℕ+ => (k : ℕ))
    · intro k hk
      exact hk
    · exact Subtype.coe_injective.injOn
  let U := ⋃ k ∈ Set.Iio N, K k
  refine ⟨B ∪ U, hB.union (hfinite.isCompact_biUnion fun k _ => hK k), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · apply (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans
    rw [Measure.map_apply (hY k) hB.isClosed.measurableSet.compl]
    have he : Y k ⁻¹' Bᶜ = {w | ENNReal.ofReal R <
        ∑' i, ENNReal.ofReal (((Y k w) i / modeWeight r i.1) ^ 2)} := by
      ext w
      change (¬ (∑' i, ENNReal.ofReal (((Y k w) i / modeWeight r i.1) ^ 2)) ≤
        ENNReal.ofReal R) ↔ _
      exact not_le
    rw [he]
    exact hN k hk
  · apply (measure_mono (Set.compl_subset_compl.mpr ?_)).trans (hbound k)
    exact (Set.subset_iUnion₂ (s := fun k (_ : k ∈ Set.Iio N) => K k) k
      (lt_of_not_ge hk)).trans Set.subset_union_right

private theorem three_term_energy_le (a b c : Mode → ℝ) :
    (∑' i, ENNReal.ofReal ((a i + b i + c i) ^ 2)) ≤
      3 * ((∑' i, ENNReal.ofReal (a i ^ 2)) + (∑' i, ENNReal.ofReal (b i ^ 2)) +
        ∑' i, ENNReal.ofReal (c i ^ 2)) := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i - c i), sq_nonneg (b i - c i)]

public section

/-- The physical Palm reference windows are tight by chart energy control and the
vanishing pinned coordinate-change error. -/
theorem hmsosPhysicalReferenceWindowTightness : HmsosPhysicalReferenceWindowTightnessStatement := by
  unfold HmsosPhysicalReferenceWindowTightnessStatement
  intro L μd μφ σd Ld A hmoment hμd hμφ hA _ hvar
  unfold PinnedLocalFieldWindowsAreTight
  intro ψ hψ hψc hψ1 hψ₀ χ hχ s hs
  obtain ⟨X, hX, hXm⟩ := exists_localFieldRealization μφ hs hψ hψc hχ
  refine ⟨X, hX, hXm, ?_⟩
  let : MeasurableSpace (lp (fun _ : Mode => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : Mode => ℝ) 2) := ⟨rfl⟩
  intro j
  let t := s / 2
  have ht : 0 < t := half_pos hs
  let μ := hmsosTransferPalmMeasure L
  let : IsProbabilityMeasure μ := hmsosTransferPalmMeasure_isProbabilityMeasure L
  let Y (k : ℕ+) (M : PlaneHoneycombMatching) := (X k (physicalPalmReferenceHeight M)).val j
  have hpr : Continuous (fun z : LocalField s χ => z.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hY (k : ℕ+) : Measurable (Y k) :=
    hpr.measurable.comp ((hXm k).comp hmsosPhysicalPalmReferenceHeight_measurable)
  suffices hT : IsTightMeasureSet (Set.range fun k => μ.map (Y k)) by
    have heq (k : ℕ+) : (μφ : Measure Height).map (fun h => (X k h).val j) = μ.map (Y k) := by
      rw [hμφ]
      exact Measure.map_map (hpr.measurable.comp (hXm k))
        hmsosPhysicalPalmReferenceHeight_measurable
    simpa only [heq] using hT
  apply window_tight_of_weighted_tail μ ht Y hY
  have hdEq : μd = hmsosDiagonalHeightLaw L :=
    Subtype.ext (hμd.trans (ProbabilityMeasure.toMeasure_map (hmsosLozengeProbabilityLaw L)).symm)
  let ρ := lozengeOrientationDensity L 2
  have hρ : 0 < ρ := L.density_positive 2
  let Ainv : Plane ≃L[ℝ] Plane := A.symm.toContinuousLinearEquiv
  let freeze (k : ℕ+) (M : PlaneHoneycombMatching) (x : Plane) :=
    let u := A.symm x
    ρ⁻¹ * (coordinateChangeCenteredHeight L M
      (u 0 * ((k : ℕ) : ℝ), u 1 * ((k : ℕ) : ℝ)) - cellHeight μd k (matchingHeight M) u)
  let Cfreeze := ρ⁻¹ * (30 + |lozengeOrientationDensity L 0| + |lozengeOrientationDensity L 1|)
  have hCfreeze : 0 ≤ Cfreeze := by dsimp [Cfreeze]; positivity
  have hfm (k : ℕ+) (M : PlaneHoneycombMatching) : Measurable (freeze k M) := by
    have hcon : Continuous (fun x : Plane =>
      coordinateChangeCenteredHeight L M ((A.symm x) 0 * ((k : ℕ) : ℝ),
        (A.symm x) 1 * ((k : ℕ) : ℝ))) := by
      have h₀ := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp Ainv.continuous
      have h₁ := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp Ainv.continuous
      exact (coordinateChangeCenteredHeight_continuous L M).comp
        ((h₀.mul_const _).prodMk (h₁.mul_const _))
    exact (hcon.measurable.sub ((measurable_cellHeight μd k (matchingHeight M)).comp
      Ainv.continuous.measurable)).const_mul _
  have hfb (k : ℕ+) (M : PlaneHoneycombMatching) (x : Plane) : ‖freeze k M x‖ ≤ Cfreeze := by
    rw [Real.norm_eq_abs]
    dsimp only [freeze, Cfreeze]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ.le), hdEq]
    exact mul_le_mul_of_nonneg_left (diagonal_chart_freezing_bound L M k (A.symm x))
      (inv_nonneg.mpr hρ.le)
  obtain ⟨Rfreeze, hRfreeze⟩ := pinned_windowEnergy_of_uniform_bound hψ.continuous hψc hψ1 hψ₀ hχ j
    ht.le Cfreeze hCfreeze
  obtain ⟨Cchart, hCchart, hchart⟩ :=
    palm_chart_windowEnergy L μd hμd σd Ld A hvar hψ hψc hψ1 hχ j ht
  let a (k : ℕ+) (M : PlaneHoneycombMatching) (i : Mode) :=
    testPairing (μd : Measure Height) k (fun u => pinnedMode t ψ χ j i (A u)) (matchingHeight M)
  let b (k : ℕ+) (M : PlaneHoneycombMatching) (i : Mode) :=
    ∫ x, freeze k M x * pinnedMode t ψ χ j i x
  let D (k : ℕ+) (M : PlaneHoneycombMatching) (i : Mode) (x : Plane) :=
    coordinateChangeErrorDensity L M k (coordinateChangeEuclideanProductMeasurableEquiv x) *
      pinnedMode 0 ψ χ j i x
  let c (k : ℕ+) (M : PlaneHoneycombMatching) (i : Mode) := modeWeight t i.1 * ∫ x, D k M i x
  let Et (l : Mode → ℝ) := ∑' i, ENNReal.ofReal ((l i) ^ 2)
  let ec (k : ℕ+) (M : PlaneHoneycombMatching) := ∑' i, c k M i ^ 2
  have herr := coordinateChangeWindowErrorVanishesInProbability L ψ χ hmoment hψ hψc hψ1 hχ t ht j
  simp only at herr
  obtain ⟨herrdata, herrlim⟩ := herr
  have hlim : TendstoInMeasure μ ec atTop (fun _ => 0) := by
    simpa only [ec, c, D, mul_pow] using herrlim
  have hmeasMatch : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun z => hmsosMatchingHeight_continuous z).measurable
  have ha (k : ℕ+) : Measurable (fun M => Et (a k M)) :=
    Measurable.tsum fun i => (((packet10_heightPairing_measurable _ _ _).comp hmeasMatch).pow_const
      2).ennreal_ofReal
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) (by norm_num)
  have hδfin : δ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (min_le_right _ _)
  let R := ((Cchart + 1) / δ).toReal
  have hRcoe : ENNReal.ofReal R = (Cchart + 1) / δ :=
    ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hCchart, by norm_num⟩) hδ.ne')
  have hRpos : 0 < ENNReal.ofReal R := by
    rw [hRcoe]
    exact ENNReal.div_pos (ne_of_gt (zero_lt_one.trans_le le_add_self)) hδfin
  have hR₀ : 0 ≤ R := ENNReal.toReal_nonneg
  have hchartTail (k : ℕ+) : μ {M | ENNReal.ofReal R ≤ Et (a k M)} ≤ δ := by
    apply (meas_ge_le_lintegral_div (ha k).aemeasurable hRpos.ne' ENNReal.ofReal_ne_top).trans
    apply (ENNReal.div_le_iff hRpos.ne' ENNReal.ofReal_ne_top).2
    rw [hRcoe, mul_comm δ, ENNReal.div_mul_cancel hδ.ne' hδfin]
    exact (hchart k).trans le_self_add
  have herrTail : ∀ᶠ k : ℕ+ in atTop, μ {M | 1 ≤ ‖ec k M‖} ≤ δ := by
    have hh := (tendstoInMeasure_iff_measureReal_norm.mp hlim) 1 zero_lt_one
    filter_upwards [(tendsto_order.mp hh).2 δ.toReal (ENNReal.toReal_pos hδ.ne' hδfin)] with k hk
    simp only [sub_zero] at hk
    rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hδfin]
    exact ENNReal.ofReal_le_ofReal hk.le
  refine ⟨3 * (R + max 0 Rfreeze + 1), ?_⟩
  filter_upwards [herrTail] with k hk
  have hpairAE : ∀ᵐ M ∂μ, ∀ i : Mode,
      (Y k M i / modeWeight t i.1) = a k M i + b k M i + c k M i := by
    filter_upwards [(herrdata k).1] with M hM
    intro i
    change (X k (physicalPalmReferenceHeight M)).coord j i / modeWeight t i.1 = _
    have hscale : (fun x => (modeWeight t i.1)⁻¹ * pinnedMode s ψ χ j i x) =
        pinnedMode t ψ χ j i := by
      funext x
      rw [← div_eq_inv_mul, pinnedMode_div_modeWeight]
      congr 1
      dsimp [t]
      ring
    have htest : pinnedMode t ψ χ j i =
        fun x => modeWeight t i.1 * pinnedMode 0 ψ χ j i x := by
      funext x
      simp [pinnedMode, modeWeight]
    have hDint : Integrable (fun x => coordinateChangeErrorDensity L M k
        (coordinateChangeEuclideanProductMeasurableEquiv x) * pinnedMode t ψ χ j i x) := by
      simp_rw [htest, mul_left_comm (coordinateChangeErrorDensity L M k _) (modeWeight t i.1)]
      exact ((hM.1 i).const_mul _)
    obtain ⟨hf, hfc, _⟩ := pinnedMode_test hψ hψc hψ1 hχ t j i
    have hpair := physical_window_pairing_eq L μd μφ hμφ A hA k M hf.continuous hfc hDint
    rw [hX, div_eq_inv_mul, ← testPairing_const_mul, hscale, hpair]
    congr 1
    simp_rw [htest, mul_left_comm (coordinateChangeErrorDensity L M k _) (modeWeight t i.1),
      integral_const_mul]
    rfl
  let Sa : Set PlaneHoneycombMatching := {M | ENNReal.ofReal R ≤ Et (a k M)}
  let Sc : Set PlaneHoneycombMatching := {M | 1 ≤ ‖ec k M‖}
  refine (measure_mono_ae (t := Sa ∪ Sc) ?_).trans ((measure_union_le _ _).trans ?_)
  · filter_upwards [hpairAE, (herrdata k).1] with M hM hdata
    intro hMlarge
    by_contra hgood
    have haM : Et (a k M) ≤ ENNReal.ofReal R :=
      le_of_not_ge fun h => hgood (Or.inl h)
    have hcM : ec k M ≤ 1 :=
      (le_abs_self _).trans (le_of_not_ge fun h => hgood (Or.inr h))
    have hsum : Summable (fun i => c k M i ^ 2) := by
      simpa only [c, D, mul_pow] using hdata.2
    have hEc : Et (c k M) ≤ 1 := by
      rw [show Et (c k M) = ENNReal.ofReal (ec k M) from
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum).symm]
      exact (ENNReal.ofReal_le_ofReal hcM).trans_eq (by norm_num)
    have hbM : Et (b k M) ≤ ENNReal.ofReal (max 0 Rfreeze) :=
      (hRfreeze _ (hfm k M) (hfb k M)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    apply (not_le_of_gt hMlarge)
    simp_rw [hM]
    refine (three_term_energy_le _ _ _).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)), ENNReal.ofReal_add
      (add_nonneg hR₀ (le_max_left _ _)) zero_le_one,
      ENNReal.ofReal_add hR₀ (le_max_left _ _)]
    norm_num only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    gcongr
  · exact (add_le_add (hchartTail k) hk).trans
      ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (ENNReal.add_halves ε))

end

end TiltedIsing.Impl.Transfer
