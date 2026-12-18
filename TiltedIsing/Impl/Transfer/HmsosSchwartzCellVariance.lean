-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSchwartzCellFourier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Extension of the scalar spectral identity

Finite partial sums are balanced by an atom at the origin. Their limits
in the height law's (L^2) and in the spectral integral retain exactly
the original cell weights and the same spectral density (the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology
open TiltedIsing.Impl.RG
open scoped SchwartzMap ENNReal

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Site" => (ℤ × ℤ)
local notation "Height" => (Site → ℤ)

theorem heightSpectralSquare_measurableSet : MeasurableSet heightSpectralSquare := by
  rw [show heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} by
    ext p; simp [heightSpectralSquare]]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le ((PiLp.continuous_apply 2 _ i).abs) continuous_const).measurableSet

theorem norm_le_inverseDispersion_norm (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    ‖p‖ ≤ ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖ * ‖AD p‖ := by
  simpa using (AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane).le_opNorm (AD p)

private theorem heightSpectralSquare_norm_le (p : Plane) (hp : p ∈ heightSpectralSquare) :
    ‖p‖ ≤ 2 * Real.pi := by
  have hsq := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_two, ← sq_abs (p 0), ← sq_abs (p 1)] at hsq
  have h₀ := (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).2 (hp 0)
  have h₁ := (sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).2 (hp 1)
  nlinarith [norm_nonneg p, Real.pi_pos]

private theorem scalarDensity_secondMomentum_integrable
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) :
    IntegrableOn (fun p => ‖p‖ ^ 2 * density p) heightSpectralSquare := by
  obtain ⟨r, _, _, hR⟩ := integrableOn_scalarDensity_sub_leading_of_scalarSpectralDensity hs hm
  let B := Metric.ball (0 : Plane) r
  let D (p : Plane) := aStar / ‖AD p‖ ^ 2
  let N := ‖(AD.symm.toContinuousLinearEquiv : Plane →L[ℝ] Plane)‖
  have hsq : Measurable fun p : Plane => ‖p‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hDR : IntegrableOn (fun p => ‖p‖ ^ 2 * (density p - B.indicator D p))
      heightSpectralSquare := by
    apply hR.bdd_mul (c := (2 * Real.pi) ^ 2) hsq.aestronglyMeasurable
    filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (heightSpectralSquare_norm_le p hp)
  have hDL : IntegrableOn (fun p => ‖p‖ ^ 2 * B.indicator D p) heightSpectralSquare := by
    have hDs : Measurable D := measurable_const.div
      (AD.toContinuousLinearEquiv.continuous.norm.measurable.pow_const 2)
    have hBS : heightSpectralSquare ⊆ Metric.closedBall (0 : Plane) (2 * Real.pi) :=
      fun p hp => by simpa [Metric.mem_closedBall, dist_zero_right] using
        heightSpectralSquare_norm_le p hp
    have hc : IntegrableOn (fun _ : Plane => aStar * N ^ 2) heightSpectralSquare :=
      integrableOn_const ((measure_mono hBS).trans_lt (measure_closedBall_lt_top (μ := volume))).ne
    refine hc.mono' (hsq.mul (hDs.indicator Metric.isOpen_ball.measurableSet)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    have hN : 0 ≤ aStar * N ^ 2 := mul_nonneg hs.amplitude_pos.le (sq_nonneg _)
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (div_nonneg hs.amplitude_pos.le (sq_nonneg _)))]
      by_cases hz : ‖AD p‖ = 0
      · simpa [D, hz] using hN
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_le_inverseDispersion_norm AD p)
      dsimp only [N] at *
      rw [← mul_div_assoc, mul_comm (‖p‖ ^ 2)]
      apply (div_le_iff₀ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))).mpr
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left h hs.amplitude_pos.le
    · rw [Set.indicator_of_notMem hp, mul_zero, norm_zero]
      exact hN
  convert hDR.add hDL using 1
  funext p
  simp only [Pi.add_apply]
  ring

private theorem centeredHeightIncrement_memLp
    (μ : ProbabilityMeasure Height) {density : Plane → ℝ}
    (hs : CenteredHeightScalarSpectralIdentity μ density) (x : Site) :
    MemLp (fun h => coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ 0 h)
      2 (μ : Measure Height) := by
  apply (memLp_two_iff_integrable_sq ?_).mpr
    (centeredHeightIncrementVariance_of_scalarSpectralDensity hs x).1
  have hi (y : Site) : Measurable (fun h => coefficientRgCenteredHeight μ y h) :=
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply y)).sub
      measurable_const
  exact ((hi x).sub (hi 0)).aestronglyMeasurable

private theorem lp_norm_sq_eq_integral (μ : Measure Height) (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ h, (f h) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [pow_two]

private theorem heightTestPhase_chord_norm_sq (p : Plane) (x : Site) :
    ‖heightTestPhase p x - 1‖ ^ 2 = 2 * (1 - Real.cos (heightTestAngle p x)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [heightTestPhase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, one_mul, zero_add, Real.exp_zero, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq (heightTestAngle p x)]

private theorem centeredHeightIncrement_lp_bound
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site,
      ‖(centeredHeightIncrement_memLp μ hs.identity x).toLp _‖ ≤ C * heightSiteSize x := by
  let B := ∫ p in heightSpectralSquare, ‖p‖ ^ 2 * density p
  have hB : 0 ≤ B := setIntegral_nonneg heightSpectralSquare_measurableSet fun p hp =>
    mul_nonneg (sq_nonneg _) (hs.nonneg p hp)
  let C := Real.sqrt B / (2 * Real.pi)
  refine ⟨C, by positivity, fun x => ?_⟩
  let hmem := centeredHeightIncrement_memLp μ hs.identity x
  let f := hmem.toLp (fun h => coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ 0 h)
  have hvar := centeredHeightIncrementVariance_of_scalarSpectralDensity hs.identity x
  have he : ‖f‖ ^ 2 =
      (∫ p in heightSpectralSquare, ‖heightTestPhase p x - 1‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2 := by
    rw [lp_norm_sq_eq_integral, integral_congr_ae ((hmem.coeFn_toLp).mono fun h hh =>
      congrArg (fun t : ℝ => t ^ 2) hh), hvar.2.2]
    simp_rw [heightTestPhase_chord_norm_sq]
  have hmom := (scalarDensity_secondMomentum_integrable hs hm).const_mul (heightSiteSize x ^ 2)
  have hspec := hvar.2.1
  simp_rw [← heightTestPhase_chord_norm_sq] at hspec
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (heightSiteSize_nonneg x))).mp
  change ‖f‖ ^ 2 ≤ (C * heightSiteSize x) ^ 2
  dsimp only [C]
  rw [he, mul_pow (Real.sqrt B / (2 * Real.pi)), div_pow, Real.sq_sqrt hB, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm B, ← integral_const_mul]
  apply setIntegral_mono_on hspec hmom heightSpectralSquare_measurableSet
  intro p hp
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (heightSiteSize_nonneg x))).mpr
    (heightTestPhase_chord_le p x)
  rw [← mul_assoc, mul_comm (heightSiteSize x ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_right h (hs.nonneg p hp)

private theorem finite_balanced_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset Site) (w : Site → ℝ) (v : Site → E) :
    (∑ x ∈ insert 0 (s.erase 0),
      (if x = 0 then -(∑ y ∈ s.erase 0, w y) else w x) • v x) =
      ∑ x ∈ s, w x • (v x - v 0) := by
  classical
  rw [Finset.sum_insert (Finset.notMem_erase _ _)]
  simp only [ite_true, neg_smul]
  have hterm (x : Site) (hx : x ∈ s.erase 0) :
      (if x = 0 then -(∑ y ∈ s.erase 0, w y) else w x) • v x = w x • v x := by
    rw [ite_eq_right (Finset.mem_erase.mp hx).1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_smul, ← sub_eq_neg_add,
    ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro x hxs hxe
  have hx : x = 0 := by by_contra hh; exact hxe (Finset.mem_erase.mpr ⟨hh, hxs⟩)
  simp [hx]

private theorem finite_increment_variance
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hs : CenteredHeightScalarSpectralIdentity μ density) (s : Finset Site) (w : Site → ℝ) :
    (∫ h, (∑ x ∈ s, w x * (coefficientRgCenteredHeight μ x h -
      coefficientRgCenteredHeight μ 0 h)) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare,
        ‖∑ x ∈ s, (w x : ℂ) * (heightTestPhase p x - 1)‖ ^ 2 * density p) /
          (2 * Real.pi) ^ 2 := by
  classical
  let v (x : Site) := if x = 0 then -(∑ y ∈ s.erase 0, w y) else w x
  have hv : (∑ x ∈ insert 0 (s.erase 0), v x) = 0 := by
    simpa [v, smul_eq_mul] using finite_balanced_sum s w (fun _ => (1 : ℝ))
  have hH (h : Height) := finite_balanced_sum s w (fun x => coefficientRgCenteredHeight μ x h)
  have hP (p : Plane) := finite_balanced_sum s w (heightTestPhase p)
  simp only [smul_eq_mul] at hH
  have hphase (p : Plane) : heightTestPhase p 0 = 1 := by simp [heightTestPhase, heightTestAngle]
  simp only [Complex.real_smul, hphase] at hP
  simpa only [v, hH, hP] using (hs (insert 0 (s.erase 0)) v hv).2.2

private theorem heightTestFourier_eq_tsum_chord (k : ℕ+) {F : Plane → ℝ}
    (hF : Integrable F) (hF₀ : ∫ u, F u = 0) (p : Plane) :
    HasSum (fun x : Site => (heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1))
      (heightTestFourier k F p) := by
  have hw := heightTestWeight_norm_summable k hF
  have hplain : HasSum (fun x : Site => (heightTestWeight k F x : ℂ)) 0 := by
    rw [← Complex.ofReal_zero, ← hF₀]
    exact Complex.ofRealCLM.hasSum (heightTestWeight_hasSum k hF)
  have hs : Summable (fun x : Site => (heightTestWeight k F x : ℂ) * heightTestPhase p x) :=
    Summable.of_norm (by simpa [norm_mul, heightTestPhase_norm_one] using hw)
  simpa only [mul_sub, mul_one, sub_zero, heightTestFourier] using hs.hasSum.sub hplain

private theorem testPairing_eq_tsum_weight (μ : ProbabilityMeasure Height)
    (k : ℕ+) (F : Plane → ℝ) (h : Height) :
    TiltedIsing.testPairing (μ : Measure Height) k F h =
      ∑' x : Site, heightTestWeight k F x * coefficientRgCenteredHeight μ x h := by
  simp only [TiltedIsing.testPairing, coefficientRgCenteredHeight, heightTestWeight,
    heightTestCell_eq_hmsosTestCell, TiltedIsing.Impl.Transfer.hmsosTestCell]
  simp_rw [mul_comm]

private theorem ae_testPairing_eq_lp_sum
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ}
    (hs : CenteredHeightScalarSpectralIdentity μ density)
    (k : ℕ+) {F : Plane → ℝ} (hF : Integrable F) (hF₀ : ∫ u, F u = 0)
    (U : Site → Lp ℝ 2 (μ : Measure Height))
    (hU : ∀ x, U x = heightTestWeight k F x • (centeredHeightIncrement_memLp μ hs x).toLp _)
    (hUsum : Summable fun x => ‖U x‖) :
    ∀ᵐ h ∂(μ : Measure Height),
      (∑' x, U x) h = TiltedIsing.testPairing (μ : Measure Height) k F h ∧
      Summable (fun x : Site => heightTestWeight k F x * coefficientRgCenteredHeight μ x h) := by
  have hnorm : (∑' x, ‖U x‖ₑ) ≠ ∞ := tsum_enorm_ne_top_iff_summable_norm.mpr hUsum
  have hUae : ∀ᵐ h ∂(μ : Measure Height), ∀ x, U x h =
      heightTestWeight k F x * (coefficientRgCenteredHeight μ x h -
        coefficientRgCenteredHeight μ 0 h) := by
    apply ae_all_iff.mpr
    intro x
    rw [hU x]
    filter_upwards [Lp.coeFn_smul (heightTestWeight k F x)
      ((centeredHeightIncrement_memLp μ hs x).toLp _),
      (centeredHeightIncrement_memLp μ hs x).coeFn_toLp] with h h₁ h₂
    simpa [Pi.smul_apply, smul_eq_mul, h₂] using h₁
  filter_upwards [Lp.hasSum_coeFn_tsum hnorm, hUae] with h hsum he
  have hz : HasSum (heightTestWeight k F) 0 := hF₀ ▸ heightTestWeight_hasSum k hF
  have h0 := hz.mul_right (coefficientRgCenteredHeight μ 0 h)
  have htotal := hsum.add h0
  have htotal' : HasSum (fun x : Site => heightTestWeight k F x *
      coefficientRgCenteredHeight μ x h) ((∑' x, U x) h) := by
    convert htotal using 1
    · funext x
      rw [he x]
      ring
    · ring
  rw [testPairing_eq_tsum_weight]
  exact ⟨htotal'.tsum_eq.symm, htotal'.summable⟩

/-- The finite-support scalar spectral identity extends to the cell weights
of a real zero-integral Schwartz test at any fixed observation scale.
The height pairing is the original frozen cell-integral pairing. -/
theorem schwartzCellTestVariance_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (k : ℕ+) (F : 𝓢(Plane, ℝ)) (hF₀ : ∫ u, F u = 0) :
    MemLp (TiltedIsing.testPairing (μ : Measure Height) k F) 2 (μ : Measure Height) ∧
    IntegrableOn (fun p => ‖heightTestFourier k F p‖ ^ 2 * density p) heightSpectralSquare ∧
    (∫ h, (TiltedIsing.testPairing (μ : Measure Height) k F h) ^ 2 ∂(μ : Measure Height)) =
      (∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2 ∧
    (∀ᵐ h ∂(μ : Measure Height),
      Summable (fun x : Site => heightTestWeight k F x * coefficientRgCenteredHeight μ x h)) := by
  classical
  have hF : Integrable F := F.integrable
  let w := heightTestWeight k F
  let H (x : Site) : Lp ℝ 2 (μ : Measure Height) :=
    (centeredHeightIncrement_memLp μ hs.identity x).toLp _
  let U (x : Site) : Lp ℝ 2 (μ : Measure Height) := w x • H x
  obtain ⟨C, hC, hvar⟩ := centeredHeightIncrement_lp_bound hs hm
  have hmoment := (heightTestWeight_firstMoment k F).1
  have hUsum : Summable fun x => ‖U x‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => ?_) (hmoment.mul_left C)
    rw [show ‖U x‖ = ‖w x‖ * ‖H x‖ by exact norm_smul _ _]
    calc
      _ ≤ ‖w x‖ * (C * heightSiteSize x) :=
        mul_le_mul_of_nonneg_left (hvar x) (norm_nonneg _)
      _ = _ := by dsimp [w]; ring
  have hsumAE := ae_testPairing_eq_lp_sum hs.identity k hF hF₀ U (fun _ => rfl) hUsum
  have hAE : (fun h => (∑' x, U x) h) =ᵐ[(μ : Measure Height)]
      TiltedIsing.testPairing (μ : Measure Height) k F :=
    hsumAE.mono fun _ h => h.1
  have hLp := (Lp.memLp (∑' x, U x)).ae_eq hAE
  let V (s : Finset Site) (p : Plane) : ℂ :=
    ∑ x ∈ s, (w x : ℂ) * (heightTestPhase p x - 1)
  let M := ∑' x, heightSiteSize x * ‖w x‖
  have hM : 0 ≤ M := tsum_nonneg fun x =>
    mul_nonneg (heightSiteSize_nonneg x) (norm_nonneg _)
  have hV (s : Finset Site) (p : Plane) : ‖V s p‖ ≤ ‖p‖ * M := by
    calc
      _ ≤ ∑ x ∈ s, ‖(w x : ℂ) * (heightTestPhase p x - 1)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ s, ‖p‖ * (heightSiteSize x * ‖w x‖) := by
        apply Finset.sum_le_sum
        intro x _
        rw [norm_mul, Complex.norm_real]
        calc
          _ ≤ ‖w x‖ * (‖p‖ * heightSiteSize x) :=
            mul_le_mul_of_nonneg_left (heightTestPhase_chord_le p x) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact hmoment.sum_le_tsum s (fun x _ => mul_nonneg (heightSiteSize_nonneg x) (norm_nonneg _))
  have hlim (p : Plane) : Tendsto (fun s : Finset Site => V s p) atTop
      (𝓝 (heightTestFourier k F p)) :=
    (heightTestFourier_eq_tsum_chord k hF hF₀ p)
  have hbound (s : Finset Site) :
      ∀ᵐ p ∂volume.restrict heightSpectralSquare,
        ‖‖V s p‖ ^ 2 * density p‖ ≤ M ^ 2 * (‖p‖ ^ 2 * density p) := by
    filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet] with p hp
    have hn := hs.nonneg p hp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn), ← mul_assoc, mul_comm (M ^ 2),
      ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM)).mpr (hV s p)) hn
  have hcont (s : Finset Site) : Continuous (V s) := by
    unfold V heightTestPhase heightTestAngle
    fun_prop
  have hmom := (scalarDensity_secondMomentum_integrable hs hm).const_mul (M ^ 2)
  have hlimInt : Tendsto (fun s : Finset Site =>
      ∫ p in heightSpectralSquare, ‖V s p‖ ^ 2 * density p) atTop
      (𝓝 (∫ p in heightSpectralSquare, ‖heightTestFourier k F p‖ ^ 2 * density p)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => ((hcont s).norm.measurable.pow_const 2 |>.mul hm).aestronglyMeasurable)
      (Eventually.of_forall hbound) hmom
      (ae_of_all _ fun p => ((hlim p).norm.pow 2).mul_const (density p))
  have hspec : IntegrableOn (fun p => ‖heightTestFourier k F p‖ ^ 2 * density p)
      heightSpectralSquare := by
    apply hmom.mono' (((continuous_heightTestFourier_of_integrable k hF).norm.measurable.pow_const
      2).mul hm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem heightSpectralSquare_measurableSet] with p hp
    exact le_of_tendsto ((hlim p).norm.pow 2 |>.mul_const (density p) |>.norm)
      (Eventually.of_forall fun s => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hs.nonneg p hp))]
        rw [← mul_assoc, mul_comm (M ^ 2), ← mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hM)).mpr (hV s p)) (hs.nonneg p hp))
  refine ⟨hLp, hspec, ?_, hsumAE.mono fun _ h => h.2⟩
  have he (s : Finset Site) :
      ‖∑ x ∈ s, U x‖ ^ 2 = (∫ p in heightSpectralSquare, ‖V s p‖ ^ 2 * density p) /
        (2 * Real.pi) ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    have hsum := Lp.coeFn_finsetSum s U
    have hterms : ∀ᵐ h ∂(μ : Measure Height), ∀ x : Site,
        (U x) h = w x * (coefficientRgCenteredHeight μ x h -
          coefficientRgCenteredHeight μ 0 h) := ae_all_iff.mpr fun x => by
      filter_upwards [Lp.coeFn_smul (w x) (H x),
        (centeredHeightIncrement_memLp μ hs.identity x).coeFn_toLp] with h h₁ h₂
      exact show (U x) h = w x * (coefficientRgCenteredHeight μ x h -
        coefficientRgCenteredHeight μ 0 h) by simpa [U, H, h₂, Pi.smul_apply, smul_eq_mul] using h₁
    rw [integral_congr_ae (g := fun h => (∑ x ∈ s, w x *
      (coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ 0 h)) ^ 2) (by
      filter_upwards [hsum, hterms] with h hh hx
      rw [hh]
      simp only [Finset.sum_apply, hx])]
    exact finite_increment_variance hs.identity s w
  have hLeft : Tendsto (fun s : Finset Site => ‖∑ x ∈ s, U x‖ ^ 2) atTop
      (𝓝 (‖∑' x, U x‖ ^ 2)) :=
    (show Tendsto (fun s : Finset Site => ∑ x ∈ s, U x) atTop (𝓝 (∑' x, U x)) from
      (Summable.of_norm hUsum).hasSum).norm.pow 2
  have hEq := tendsto_nhds_unique hLeft
    ((hlimInt.div_const ((2 * Real.pi) ^ 2)).congr fun s => (he s).symm)
  rw [← hEq, lp_norm_sq_eq_integral]
  exact integral_congr_ae (hAE.symm.mono fun _ h => congrArg (fun t : ℝ => t ^ 2) h)

/-- Linearity of the frozen pairing on two zero-integral Schwartz tests, on
the almost-sure event of summability furnished by the scalar identity. -/
theorem ae_testPairing_sub_of_measurable_scalarSpectralDensity
    {μ : ProbabilityMeasure Height} {density : Plane → ℝ} {aStar : ℝ}
    {AD : Plane ≃ₗ[ℝ] Plane} (hs : CenteredHeightScalarSpectralDensity μ density aStar AD)
    (hm : Measurable density) (k : ℕ+) (F G : 𝓢(Plane, ℝ))
    (hF : ∫ u, F u = 0) (hG : ∫ u, G u = 0) :
    ∀ᵐ h ∂(μ : Measure Height),
      TiltedIsing.testPairing (μ : Measure Height) k (F - G : 𝓢(Plane, ℝ)) h =
        TiltedIsing.testPairing (μ : Measure Height) k F h -
          TiltedIsing.testPairing (μ : Measure Height) k G h := by
  have hf := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hm k F hF).2.2.2
  have hg := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs hm k G hG).2.2.2
  have hweight (x : Site) :
      heightTestWeight k (F - G : 𝓢(Plane, ℝ)) x =
        heightTestWeight k F x - heightTestWeight k G x := by
    simp only [heightTestWeight, sub_apply]
    exact integral_sub F.integrable.integrableOn G.integrable.integrableOn
  filter_upwards [hf, hg] with h hfs hgs
  simp_rw [testPairing_eq_tsum_weight, hweight, sub_mul]
  exact hfs.tsum_sub hgs

end
end TiltedIsing.Impl.Height
end
