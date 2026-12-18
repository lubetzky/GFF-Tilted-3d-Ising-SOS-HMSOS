-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PhysicalLocalLimitStatement
import all TiltedIsing.Impl.V2.LocalFieldRealization
import all TiltedIsing.Impl.V2.LocalFieldFourier
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import all TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiCommonLift
import TiltedIsing.Impl.V2.PinnedModeFidi
import TiltedIsing.Impl.RG.HeightCurrentGaussian

/-! # Uniform window energy and ergodic decay of the reconstruction displacement -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Set Function TiltedIsing.V2
  TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped ENNReal ContDiff

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mode" => ((ℤ × ℤ) × Bool)

private theorem displacementPairing_tendstoInMeasure (ν : ProbabilityMeasure Height)
    (hstat : HmsosStationaryErgodicDisplacement (ν : Measure Height))
    (hsq : Integrable (fun R : Height => (R 0 : ℝ) ^ 2) (ν : Measure Height))
    {f : Plane → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    TendstoInMeasure (ν : Measure Height) (fun k R => testPairing ν k f R)
      atTop (fun _ => 0) := by
  let e : Plane ≃ₜ DiagonalPoint :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans Homeomorph.finTwoArrow
  let F := f ∘ e.symm
  have hF : Continuous F := hf.comp e.symm.continuous
  have hFc : HasCompactSupport F := hfc.comp_homeomorph e.symm
  have htest : coordinateChangeProductTest F = f := by
    funext u
    change f (e.symm (e u)) = f u
    rw [e.symm_apply_apply]
  obtain ⟨B, hB⟩ := hFc.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hrad : ∀ u ∈ tsupport F, ‖u‖ ≤ (N : ℝ) := fun u hu => (hB u hu).trans hN.le
  refine TendstoInMeasure.congr' (Eventually.of_forall fun k => ?_) EventuallyEq.rfl
    (hmsosDisplacement_finiteCellSum_tendstoInMeasure hstat hsq F hF hFc N hrad)
  refine Eventually.of_forall fun R => ?_
  dsimp only
  rw [← htest, hmsosTestPairing_eq_finite_sum _ _ _ hFc N hrad]
  simp_rw [hmsosDisplacement_mean_const hstat]

private theorem measurable_cellHeight_uncurry (ν : ProbabilityMeasure Height) (k : ℕ+) :
    Measurable (fun p : Height × Plane => cellHeight ν k p.1 p.2) := by
  unfold cellHeight coefficientRgCenteredHeight
  apply Measurable.sub
  · have he : Measurable (fun p : Height × (ℤ × ℤ) => p.1 p.2) :=
      measurable_from_prod_countable_left fun x => measurable_pi_apply x
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (he.comp (measurable_fst.prodMk (measurable_heightSpectralCellSite k |>.comp measurable_snd)))
  · exact (measurable_of_countable (fun z : ℤ × ℤ =>
      ∫ g, (g z : ℝ) ∂(ν : Measure Height))).comp
        ((measurable_heightSpectralCellSite k).comp measurable_snd)

private theorem lintegral_cellHeight_sq (ν : ProbabilityMeasure Height)
    (hstat : HmsosStationaryErgodicDisplacement (ν : Measure Height))
    (hsq : Integrable (fun R : Height => (R 0 : ℝ) ^ 2) (ν : Measure Height))
    (k : ℕ+) (m : Measure Plane) [SFinite m] :
    (∫⁻ R, ∫⁻ u, ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2) ∂m ∂(ν : Measure Height)) =
      ENNReal.ofReal (Var[fun R : Height => (R 0 : ℝ); (ν : Measure Height)]) * m univ := by
  have hsite : ∀ z : ℤ × ℤ,
      (∫⁻ R, ENNReal.ofReal (((R z : ℝ) - ∫ g, (g z : ℝ) ∂(ν : Measure Height)) ^ 2)
        ∂(ν : Measure Height)) =
        ENNReal.ofReal (Var[fun R : Height => (R 0 : ℝ); (ν : Measure Height)]) := by
    intro z
    rw [hmsosDisplacement_mean_const hstat z]
    let c := ∫ R : Height, (R 0 : ℝ) ∂(ν : Measure Height)
    let f : Height → ℝ := fun R => ((R 0 : ℝ) - c) ^ 2
    have hf : Measurable f := ((hmsosDisplacementEval_measurable 0).sub_const c).pow_const 2
    have hfi : Integrable f (ν : Measure Height) :=
      (memLp_two_iff_integrable_sq (((hmsosDisplacementEval_measurable 0).sub_const c).aestronglyMeasurable)).mp
        ((hmsosDisplacementEval_memLp hstat hsq 0).sub (memLp_const c))
    have hcomp : (fun R : Height => ENNReal.ofReal (((R z : ℝ) - c) ^ 2)) =
        (ENNReal.ofReal ∘ f) ∘ hmsosDisplacementShift z := by
      funext R
      simp [f, hmsosDisplacementShift]
    change (∫⁻ R, ENNReal.ofReal (((R z : ℝ) - c) ^ 2) ∂(ν : Measure Height)) = _
    rw [hcomp]
    change (∫⁻ R, (ENNReal.ofReal ∘ f) (hmsosDisplacementShift z R) ∂(ν : Measure Height)) = _
    calc
      _ = ∫⁻ R, ENNReal.ofReal (f R) ∂(ν : Measure Height) :=
        (hstat.1 z).lintegral_comp hf.ennreal_ofReal
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => sq_nonneg _),
          ProbabilityTheory.variance_eq_integral (hmsosDisplacementEval_measurable 0).aemeasurable]
  rw [lintegral_lintegral_swap (f := fun R u => ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2))
    ((measurable_cellHeight_uncurry ν k).norm.pow_const 2).ennreal_ofReal.aemeasurable]
  simp only [cellHeight, coefficientRgCenteredHeight, Real.norm_eq_abs, sq_abs, hsite, lintegral_const]

private theorem memLp_restrict_compact {f : Plane → ℝ} (hf : Measurable f)
    (hb : BoundedOnCompacts f) {K : Set Plane} (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb K hK
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with u hu
  exact hC u hu

private theorem pin_sq_le (ν : ProbabilityMeasure Height) (k : ℕ+) (R : Height)
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    (testPairing ν k ψ R) ^ 2 ≤
      (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) *
        (∫ u in tsupport ψ, ‖cellHeight ν k R u‖ ^ 2) := by
  let v := cellHeight ν k R
  let m := (volume : Measure Plane).restrict (tsupport ψ)
  have hv := memLp_restrict_compact (measurable_cellHeight ν k R)
    (fun K hK => (cellHeight_bounded_on_compact ν k R K hK).imp fun _ h => h.2) hψc.isCompact
  have hp := memLp_restrict_compact hψ.measurable (continuous_boundedOnCompacts hψ) hψc.isCompact
  have heq : testPairing ν k ψ R = ∫ u, v u * ψ u ∂m := by
    rw [← integral_cellHeight_test ν k R ψ (hψ.integrable_of_hasCompactSupport hψc) hψc]
    change (∫ u, v u * ψ u) = ∫ u in tsupport ψ, v u * ψ u
    rw [← integral_indicator hψc.isCompact.measurableSet]
    congr 1
    funext u
    by_cases hu : u ∈ tsupport ψ
    · simp [hu]
    · simp [hu, image_eq_zero_of_notMem_tsupport hu]
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := m) Real.HolderConjugate.two_two
    (show MemLp v (ENNReal.ofReal 2) m by simpa using hv)
    (show MemLp ψ (ENNReal.ofReal 2) m by simpa using hp)
  norm_num only [Real.rpow_two, one_div, Real.sqrt_eq_rpow] at hholder
  have hbound : ‖testPairing ν k ψ R‖ ≤
      √(∫ u, ‖v u‖ ^ 2 ∂m) * √(∫ u, ‖ψ u‖ ^ 2 ∂m) := by
    rw [heq]
    exact (norm_integral_le_integral_norm _).trans (by simpa only [norm_mul, Real.sqrt_eq_rpow, one_div] using hholder)
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hbound
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_comm] at h
  exact h

private theorem pinnedWindow_sq_le (ν : ProbabilityMeasure Height) (k : ℕ+) (R : Height)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ u ∈ halfPeriodBox (period j), ‖χ j u‖ ≤ D) :
    (∑' i : Mode, ENNReal.ofReal ((testPairing ν k (pinnedMode 0 ψ χ j i) R) ^ 2)) ≤
      ENNReal.ofReal (2 * (period j * D) ^ 2) *
        ((∫⁻ u in periodBox (period j), ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2)) +
          ENNReal.ofReal (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * volume (periodBox (period j)) *
            (∫⁻ u in tsupport ψ, ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2))) := by
  let L := period j
  let U := periodBox L
  let v := cellHeight ν k R
  let c := testPairing ν k ψ R
  let w := pinnedHeight ν k R ψ
  have hw := measurable_pinnedHeight ν k R ψ
  have hwb := boundedOnCompacts_pinnedHeight ν k R ψ
  let a := windowArray (s := 0) le_rfl χ j (memLp_torusWindow hχ j hw hwb)
  have ha (i : Mode) : a i = testPairing ν k (pinnedMode 0 ψ χ j i) R := by
    rw [windowArray_apply (hχ := hχ), integral_windowMode_pinnedHeight ν k R hψ hψc hχ j i]
  have hnorm := windowArray_norm_le (s := 0) le_rfl hχ j hw hwb hD₀ hD
  have hnormSq : ‖a‖ ^ 2 ≤ (L * D) ^ 2 * ∫ u in U, ‖w u‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      (mul_nonneg (period_pos j).le hD₀) ENNReal.toReal_nonneg)).mpr hnorm
    rw [mul_pow, lpNorm_sq_eq_integral (memLp_periodBox hw hwb (period j))] at h
    exact h
  have haSq : ‖a‖ ^ 2 = ∑' i : Mode, (a i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞))
      (by norm_num) a
  have hsummable : Summable (fun i : Mode => (a i) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using a.2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hv := memLp_periodBox (measurable_cellHeight ν k R)
    (fun K hK => (cellHeight_bounded_on_compact ν k R K hK).imp fun _ h => h.2) L
  have hwi := (memLp_periodBox hw hwb L).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hvi := hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hU : volume U ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono (periodBox_subset_halfPeriodBox L)).trans_lt
      (isCompact_halfPeriodBox L).measure_lt_top).ne
  let : IsFiniteMeasure ((volume : Measure Plane).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hU⟩
  have hcomp : (∫ u in U, ‖w u‖ ^ 2) ≤
      2 * (∫ u in U, ‖v u‖ ^ 2) + 2 * c ^ 2 * (volume U).toReal := by
    calc
      _ ≤ ∫ u in U, (2 * ‖v u‖ ^ 2 + 2 * c ^ 2) := by
        apply integral_mono hwi ((hvi.const_mul 2).add (integrable_const _))
        intro u
        change ‖v u - c‖ ^ 2 ≤ 2 * ‖v u‖ ^ 2 + 2 * c ^ 2
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (v u + c)]
      _ = _ := by rw [integral_add (hvi.const_mul 2) (integrable_const _), integral_const_mul]
                  simp [Measure.real, smul_eq_mul, mul_comm, U, v]
  have hpin := pin_sq_le ν k R hψ.continuous hψc
  have hψi : 0 ≤ ∫ u in tsupport ψ, ‖ψ u‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hvs := (memLp_restrict_compact (measurable_cellHeight ν k R)
    (fun K hK => (cellHeight_bounded_on_compact ν k R K hK).imp fun _ h => h.2)
    hψc.isCompact).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simp_rw [← ha]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsummable, ← haSq]
  have hbound : ‖a‖ ^ 2 ≤ 2 * (L * D) ^ 2 * ((∫ u in U, ‖v u‖ ^ 2) +
      (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * (volume U).toReal * (∫ u in tsupport ψ, ‖v u‖ ^ 2)) := by
    refine hnormSq.trans ((mul_le_mul_of_nonneg_left hcomp (sq_nonneg (L * D))).trans ?_)
    calc
      _ ≤ (L * D) ^ 2 * (2 * (∫ u in U, ‖v u‖ ^ 2) +
          2 * ((∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * (∫ u in tsupport ψ, ‖v u‖ ^ 2)) *
            (volume U).toReal) := by gcongr
      _ = 2 * (L * D) ^ 2 * ((∫ u in U, ‖v u‖ ^ 2) +
          (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * (volume U).toReal *
            (∫ u in tsupport ψ, ‖v u‖ ^ 2)) := by ring
  have he := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_mul (p := 2 * (L * D) ^ 2) (by positivity), ENNReal.ofReal_add
      (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    ENNReal.ofReal_mul (p := (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * (volume U).toReal)
      (mul_nonneg hψi ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hψi, ENNReal.ofReal_toReal hU,
    ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hvs (Eventually.of_forall fun _ => sq_nonneg _)] at he
  exact he

/-- Pinned displacement windows have uniformly bounded unweighted energy and each mode
vanishes in probability. -/
theorem hmsosDisplacementWindowEstimate : HmsosDisplacementWindowEstimateStatement := by
  intro ν hstat hsq ψ hψ hψc hψ1 _ χ hχ j
  dsimp only
  refine ⟨fun k i => Weak51.packet10_heightPairing_measurable _ k _, ?_, fun i => ?_⟩
  · let U := periodBox (period j)
    let m := (volume : Measure Plane).restrict U
    let n := (volume : Measure Plane).restrict (tsupport ψ)
    let V := ENNReal.ofReal (Var[fun R : Height => (R 0 : ℝ); (ν : Measure Height)])
    obtain ⟨M, hM⟩ := continuous_boundedOnCompacts (hχ j).1.continuous
      _ (isCompact_halfPeriodBox (period j))
    let D := max M 0
    have hD : ∀ u ∈ halfPeriodBox (period j), ‖χ j u‖ ≤ D :=
      fun u hu => (hM u hu).trans (le_max_left _ _)
    let A := ENNReal.ofReal (2 * (period j * D) ^ 2)
    let B := ENNReal.ofReal (∫ u in tsupport ψ, ‖ψ u‖ ^ 2) * volume U
    have hU : volume U < (∞ : ℝ≥0∞) :=
      (measure_mono (periodBox_subset_halfPeriodBox _)).trans_lt
        (isCompact_halfPeriodBox _).measure_lt_top
    let : IsFiniteMeasure m := ⟨by
      change (volume.restrict U) univ < (∞ : ℝ≥0∞)
      rwa [Measure.restrict_apply_univ]⟩
    let : IsFiniteMeasure n := ⟨by
      change (volume.restrict (tsupport ψ)) univ < (∞ : ℝ≥0∞)
      rw [Measure.restrict_apply_univ]
      exact hψc.isCompact.measure_lt_top⟩
    let C := A * (V * m univ + B * (V * n univ))
    have hC : C < (∞ : ℝ≥0∞) := by
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
          ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩)
    refine ⟨C.toReal, fun k => ?_⟩
    rw [ENNReal.ofReal_toReal hC.ne]
    let g (R : Height) (u : Plane) := ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2)
    have hm (μ : Measure Plane) [SFinite μ] :
        Measurable (fun R : Height => ∫⁻ u, g R u ∂μ) :=
      Measurable.lintegral_prod_right
        ((measurable_cellHeight_uncurry ν k).norm.pow_const 2).ennreal_ofReal
    refine (lintegral_mono (pinnedWindow_sq_le ν k · hψ hψc hχ j (le_max_right _ _) hD)).trans_eq ?_
    change (∫⁻ R, A * ((∫⁻ u, g R u ∂m) + B * ∫⁻ u, g R u ∂n) ∂(ν : Measure Height)) = C
    rw [lintegral_const_mul (f := fun R => (∫⁻ u, g R u ∂m) + B * ∫⁻ u, g R u ∂n) _
          ((hm m).add ((hm n).const_mul B)),
      lintegral_add_left (f := fun R => ∫⁻ u, g R u ∂m)
        (g := fun R => B * ∫⁻ u, g R u ∂n) (hm m),
      lintegral_const_mul _ (hm n)]
    change A * ((∫⁻ R, ∫⁻ u, ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2) ∂m ∂(ν : Measure Height)) +
      B * (∫⁻ R, ∫⁻ u, ENNReal.ofReal (‖cellHeight ν k R u‖ ^ 2) ∂n ∂(ν : Measure Height))) = C
    rw [lintegral_cellHeight_sq ν hstat hsq k m, lintegral_cellHeight_sq ν hstat hsq k n]
  · obtain ⟨hf, hfc, _⟩ := pinnedMode_test hψ hψc hψ1 hχ 0 j i
    exact displacementPairing_tendstoInMeasure ν hstat hsq hf.continuous hfc

end TiltedIsing.Impl.Transfer

end
