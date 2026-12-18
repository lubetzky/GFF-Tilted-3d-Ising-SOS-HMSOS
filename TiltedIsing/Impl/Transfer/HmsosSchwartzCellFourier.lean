-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic

/-! # Cell Fourier series of Schwartz tests

The cell-integral weights in the proof of Corollary 5.57 [`cor:height-covariance-limit`] have an absolutely summable
first lattice moment for Schwartz tests. Cancellation and translation give
the bounds used for the covariance extension in the proof of Theorem 5.58 [`thm:dimer-height-gff`].
-/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace

noncomputable section

local notation "Plane" => HeightTestPlane
local notation "Site" => (ℤ × ℤ)

/-- The first lattice moment used for the cell weights. -/
@[expose] def heightSiteSize (x : Site) : ℝ := |(x.1 : ℝ)| + |(x.2 : ℝ)|

theorem heightSiteSize_nonneg (x : Site) : 0 ≤ heightSiteSize x := by
  unfold heightSiteSize
  positivity

theorem heightTestCell_eq_preimage_site (k : ℕ+) (x : Site) :
    heightTestCell k x = heightSpectralCellSite k ⁻¹' {x} := by
  ext u
  rw [heightTestCell_eq_hmsosTestCell]
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  rcases x with ⟨a, b⟩
  simp only [TiltedIsing.Impl.Transfer.hmsosTestCell, heightSpectralCellSite,
    Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    div_le_iff₀ hk, lt_div_iff₀ hk, Int.floor_eq_iff]
  tauto

private theorem heightTestCell_hasSum_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} (hf : Integrable f) (k : ℕ+) :
    HasSum (fun x : Site => ∫ u in heightTestCell k x, f u) (∫ u, f u) := by
  simp_rw [heightTestCell_eq_preimage_site]
  have hm (x : Site) : MeasurableSet (heightSpectralCellSite k ⁻¹' {x}) :=
    (measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k)
  have hd : Pairwise (Function.onFun Disjoint (fun x : Site =>
      heightSpectralCellSite k ⁻¹' {x})) :=
    fun x y hxy => (Set.disjoint_singleton.mpr hxy).preimage _
  have hcover : (⋃ x : Site, heightSpectralCellSite k ⁻¹' {x}) = Set.univ := by ext; simp
  have hi : IntegrableOn f (⋃ x : Site, heightSpectralCellSite k ⁻¹' {x}) := by
    simpa [hcover] using hf
  simpa [hcover] using hasSum_integral_iUnion hm hd hi

theorem heightTestWeight_hasSum (k : ℕ+) {F : Plane → ℝ} (hF : Integrable F) :
    HasSum (heightTestWeight k F) (∫ u, F u) :=
  heightTestCell_hasSum_integral hF k

theorem heightTestWeight_norm_summable (k : ℕ+) {F : Plane → ℝ} (hF : Integrable F) :
    Summable (fun x : Site => ‖heightTestWeight k F x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) F)
    (heightTestCell_hasSum_integral hF.norm k).summable

private theorem heightSiteSize_cell_le (k : ℕ+) (x : Site) {u : Plane}
    (hu : u ∈ heightTestCell k x) :
    heightSiteSize x ≤ 2 * ((k : ℕ) : ℝ) * (‖u‖ + 1) := by
  rw [heightTestCell_eq_preimage_site] at hu
  have hx : heightSpectralCellSite k u = x := hu
  have hk : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hb (i : Fin 2) : |(⌊u i * ((k : ℕ) : ℝ)⌋ : ℝ)| ≤ ((k : ℕ) : ℝ) * ‖u‖ + 1 := by
    let t := u i * ((k : ℕ) : ℝ)
    have ht : |t| ≤ ((k : ℕ) : ℝ) * ‖u‖ := by
      rw [show t = u i * ((k : ℕ) : ℝ) from rfl, abs_mul, abs_of_nonneg (a := ((k : ℕ) : ℝ)) (by positivity)]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
        (by positivity)
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one t, neg_abs_le t],
      by linarith [Int.floor_le t, le_abs_self t]⟩
  rw [← hx]
  unfold heightSiteSize heightSpectralCellSite
  dsimp only
  linarith [hb 0, hb 1]

/-- The absolute first moment of the cell weights costs one factor of the observation scale. -/
theorem heightTestWeight_firstMoment (k : ℕ+) (F : 𝓢(Plane, ℝ)) :
    Summable (fun x : Site => heightSiteSize x * ‖heightTestWeight k F x‖) ∧
    (∑' x : Site, heightSiteSize x * ‖heightTestWeight k F x‖) ≤
      2 * ((k : ℕ) : ℝ) * ∫ u, (‖u‖ + 1) * ‖F u‖ := by
  have hF : Integrable F := F.integrable (μ := volume)
  have hM : Integrable (fun u : Plane => (‖u‖ + 1) * ‖F u‖) := by
    convert (F.integrable_pow_mul volume 1).add hF.norm using 1
    funext u
    simp [add_mul, Pi.add_apply]
  let K : ℝ := 2 * ((k : ℕ) : ℝ)
  let b (x : Site) : ℝ := ∫ u in heightTestCell k x, K * ((‖u‖ + 1) * ‖F u‖)
  have hb := heightTestCell_hasSum_integral (hM.const_mul K) k
  have hle (x : Site) : heightSiteSize x * ‖heightTestWeight k F x‖ ≤ b x := by
    calc
      _ ≤ heightSiteSize x * ∫ u in heightTestCell k x, ‖F u‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (heightSiteSize_nonneg x)
      _ = ∫ u in heightTestCell k x, heightSiteSize x * ‖F u‖ := (integral_const_mul _ _).symm
      _ ≤ b x := by
        apply setIntegral_mono_on (hF.norm.const_mul _).integrableOn
          (hM.const_mul _).integrableOn
          ((measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k) |>.congr
            (heightTestCell_eq_preimage_site k x).symm)
        intro u hu
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (heightSiteSize_cell_le k x hu) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun x => mul_nonneg (heightSiteSize_nonneg x) (norm_nonneg _))
    hle hb.summable
  refine ⟨hs, (hs.tsum_le_tsum hle hb.summable).trans_eq ?_⟩
  exact hb.tsum_eq.trans (integral_const_mul _ _)

theorem heightTestPhase_norm_one (p : Plane) (x : Site) : ‖heightTestPhase p x‖ = 1 := by
  simp [heightTestPhase, Complex.norm_exp, Complex.mul_re]

theorem heightTestPhase_chord_le (p : Plane) (x : Site) :
    ‖heightTestPhase p x - 1‖ ≤ ‖p‖ * heightSiteSize x := by
  have hp (i : Fin 2) : |p i| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  have hangle : |heightTestAngle p x| ≤ ‖p‖ * heightSiteSize x := by
    unfold heightTestAngle heightSiteSize
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add]
    gcongr
    · exact hp 0
    · exact hp 1
  rw [heightTestPhase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ hangle
  have hs := Real.abs_sin_le_abs (x := heightTestAngle p x / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith

theorem heightTestFourier_as_integral (k : ℕ+) {F : Plane → ℝ} (hF : Integrable F)
    (p : Plane) :
    heightTestFourier k F p =
      ∫ u, heightTestPhase p (heightSpectralCellSite k u) * (F u : ℂ) := by
  let J (u : Plane) : ℂ := heightTestPhase p (heightSpectralCellSite k u) * (F u : ℂ)
  have hJ : Integrable J := hF.ofReal.bdd_mul
    ((measurable_of_countable (heightTestPhase p)).comp
      (measurable_heightSpectralCellSite k)).aestronglyMeasurable
    (ae_of_all _ fun u => (heightTestPhase_norm_one p (heightSpectralCellSite k u)).le)
  rw [← (heightTestCell_hasSum_integral hJ k).tsum_eq]
  unfold heightTestFourier
  congr 1
  funext x
  have hm : MeasurableSet (heightTestCell k x) := by
    rw [heightTestCell_eq_preimage_site]
    exact (measurableSet_singleton x).preimage (measurable_heightSpectralCellSite k)
  rw [setIntegral_congr_fun hm (g := fun u => heightTestPhase p x * (F u : ℂ)) (fun u hu => by
    rw [heightTestCell_eq_preimage_site] at hu
    have hx : heightSpectralCellSite k u = x := hu
    simp [J, hx]), integral_const_mul, integral_complex_ofReal, heightTestWeight, mul_comm]

theorem continuous_heightTestFourier_of_integrable (k : ℕ+) {F : Plane → ℝ} (hF : Integrable F) :
    Continuous (heightTestFourier k F) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (heightTestFourier k F) (𝓝 p) (𝓝 (heightTestFourier k F p))
  have he := funext (heightTestFourier_as_integral k hF)
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖F u‖)
    (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ae_of_all _ fun u => ?_)
    hF.norm (ae_of_all _ fun u => ?_)
  · exact ((measurable_of_countable (heightTestPhase q)).comp
      (measurable_heightSpectralCellSite k)).aestronglyMeasurable.mul hF.ofReal.aestronglyMeasurable
  · simp [heightTestPhase_norm_one]
  · apply Continuous.tendsto
    unfold heightTestPhase heightTestAngle
    fun_prop

private def heightCellStep (k : ℕ+) (i : Fin 2) : Plane :=
  (((k : ℕ) : ℝ)⁻¹) • EuclideanSpace.single i 1

private theorem heightCellStep_norm (k : ℕ+) (i : Fin 2) :
    ‖heightCellStep k i‖ = ((k : ℕ) : ℝ)⁻¹ := by
  simp [heightCellStep, norm_smul]

private theorem phase_cell_translate (k : ℕ+) (p u : Plane) (i : Fin 2) :
    heightTestPhase p (heightSpectralCellSite k (u + heightCellStep k i)) =
      Complex.exp (Complex.I * (p i : ℂ)) * heightTestPhase p (heightSpectralCellSite k u) := by
  have hk : ((k : ℕ) : ℝ) ≠ 0 := by positivity
  have ha (j : Fin 2) : (u + heightCellStep k i) j * ((k : ℕ) : ℝ) =
      u j * ((k : ℕ) : ℝ) + if j = i then 1 else 0 := by
    by_cases hji : j = i
    · subst j
      simp [heightCellStep, add_mul, hk]
    · simp [heightCellStep, EuclideanSpace.single, hji]
  have he : heightTestAngle p (heightSpectralCellSite k (u + heightCellStep k i)) =
      p i + heightTestAngle p (heightSpectralCellSite k u) := by
    unfold heightSpectralCellSite heightTestAngle
    rw [ha 0, ha 1]
    fin_cases i <;> simp [Int.floor_add_one] <;> ring
  rw [heightTestPhase, he, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem heightTestExpFactor_lower (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi) * |t| ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhalf : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht2 : |t / 2| ≤ Real.pi := by rw [hhalf]; linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi ht2, hhalf]
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |t| / 2)
    (by linarith : |t| / 2 ≤ Real.pi / 2)
  nlinarith [Real.pi_pos]

private theorem heightTestCoordinate_large (p : Plane) :
    ∃ i : Fin 2, ‖p‖ / 2 ≤ |p i| := by
  have hsq : ‖p‖ ^ 2 = |p 0| ^ 2 + |p 1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, sq_abs]
  have htri : ‖p‖ ≤ |p 0| + |p 1| := by
    nlinarith [sq_nonneg (|p 0| - |p 1|), norm_nonneg p,
      abs_nonneg (p 0), abs_nonneg (p 1)]
  by_cases hp : |p 0| ≤ |p 1|
  · exact ⟨1, by linarith⟩
  · exact ⟨0, by linarith [le_of_not_ge hp]⟩

private theorem schwartz_translate_diff_integral_bound (F : 𝓢(Plane, ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Plane, ‖v‖ ≤ 1 →
      (∫ u, ‖F (u + v) - F u‖) ≤ B * ‖v‖ := by
  let S := 2 ^ (3 : ℕ) * (Finset.Iic ((3, 1) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  let E (u : Plane) : ℝ := (1 + ‖u‖) ^ (-(3 : ℝ))
  have hE : Integrable E volume := integrable_one_add_norm (r := 3) (by norm_num)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨8 * S * ∫ u, E u, mul_nonneg (by positivity)
    (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _), fun v hv => ?_⟩
  have hderiv (u z : Plane) (hz : z ∈ Metric.closedBall u 1) :
      ‖fderiv ℝ F z‖ ≤ 8 * S * E u := by
    have hnorm : 1 + ‖u‖ ≤ 2 * (1 + ‖z‖) := by
      have hd : ‖u - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      linarith [norm_sub_norm_le u z, norm_nonneg z]
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (k := 3) (n := 1)
      (m := (3, 1)) le_rfl le_rfl F z
    rw [norm_iteratedFDeriv_one] at h
    have he : E u = ((1 + ‖u‖) ^ (3 : ℕ))⁻¹ := by
      dsimp [E]
      rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = (1 + ‖u‖) ^ (3 : ℕ) * ‖fderiv ℝ F z‖ := mul_comm _ _
      _ ≤ (2 * (1 + ‖z‖)) ^ (3 : ℕ) * ‖fderiv ℝ F z‖ := by gcongr
      _ = 8 * ((1 + ‖z‖) ^ (3 : ℕ) * ‖fderiv ℝ F z‖) := by ring
      _ ≤ 8 * S := mul_le_mul_of_nonneg_left h (by norm_num)
  have hdiff (u : Plane) : ‖F (u + v) - F u‖ ≤ (8 * S * E u) * ‖v‖ := by
    have hu : u ∈ Metric.closedBall u 1 := by simp
    have huv : u + v ∈ Metric.closedBall u 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have h := (convex_closedBall u 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (F.smooth ⊤).differentiable (by simp) z) (hderiv u) hu huv
    simpa using h
  have hF : Integrable F := F.integrable
  have hFv : Integrable (fun u => F (u + v)) :=
    (measurePreserving_add_right volume v).integrable_comp_of_integrable hF
  have hg : Integrable (fun u => (8 * S * E u) * ‖v‖) := (hE.const_mul _).mul_const _
  refine (integral_mono (hFv.sub hF).norm hg hdiff).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]

private theorem heightTestFourier_translate_mul_bound (k : ℕ+) (F : 𝓢(Plane, ℝ))
    (p : Plane) (i : Fin 2) :
    ‖(Complex.exp (Complex.I * (p i : ℂ)) - 1) * heightTestFourier k F p‖ ≤
      ∫ u, ‖F (u + heightCellStep k i) - F u‖ := by
  let v := heightCellStep k i
  let P (u : Plane) := heightTestPhase p (heightSpectralCellSite k u)
  let A := Complex.exp (Complex.I * (p i : ℂ))
  have hF : Integrable F := F.integrable
  have hFv : Integrable (fun u => F (u + v)) :=
    (measurePreserving_add_right volume v).integrable_comp_of_integrable hF
  have hP : AEStronglyMeasurable P volume :=
    ((measurable_of_countable (heightTestPhase p)).comp
      (measurable_heightSpectralCellSite k)).aestronglyMeasurable
  have hint (f : Plane → ℝ) (hf : Integrable f) :
      Integrable (fun u => P u * (f u : ℂ)) :=
    hf.ofReal.bdd_mul hP (ae_of_all _ fun u => (heightTestPhase_norm_one p _).le)
  have htrans : (∫ u, A * (P u * (F (u + v) : ℂ))) = ∫ u, P u * (F u : ℂ) := by
    have he (u : Plane) : P (u + v) = A * P u := phase_cell_translate k p u i
    simpa only [he, mul_assoc] using integral_add_right_eq_self
      (fun u => P u * (F u : ℂ)) v (μ := volume)
  rw [integral_const_mul] at htrans
  have hA : ‖A‖ = 1 := by simp [A, Complex.norm_exp, Complex.mul_re]
  rw [heightTestFourier_as_integral k hF]
  change ‖(A - 1) * (∫ u, P u * (F u : ℂ))‖ ≤ _
  have hrewrite : (A - 1) * (∫ u, P u * (F u : ℂ)) =
      A * (∫ u, P u * (F u : ℂ)) - A * (∫ u, P u * (F (u + v) : ℂ)) := by
    rw [sub_mul, one_mul, htrans]
  rw [hrewrite, ← mul_sub, norm_mul, hA, one_mul,
    ← integral_sub (hint F hF) (hint _ hFv)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  simp only [← mul_sub, norm_mul, P, heightTestPhase_norm_one, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, v, norm_sub_rev]

/-- The zero-sum cancellation and one summed finite difference give a scale-uniform
bound, sufficient for the scalar covariance integrals in two dimensions. -/
theorem heightTestFourier_schwartz_bound (F : 𝓢(Plane, ℝ)) (hF₀ : ∫ u, F u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ+) (p : Plane), p ∈ heightSpectralSquare →
      ‖heightTestFourier k F p‖ ≤ C * min (((k : ℕ) : ℝ) * ‖p‖)
        (1 + ((k : ℕ) : ℝ) * ‖p‖)⁻¹ := by
  have hF : Integrable F := F.integrable
  let L := ∫ u, ‖F u‖
  let W := ∫ u, (‖u‖ + 1) * ‖F u‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hW : 0 ≤ W := integral_nonneg fun _ => by positivity
  obtain ⟨B, hB, hdiff⟩ := schwartz_translate_diff_integral_bound F
  let C := 1 + 2 * W + 2 * L + 2 * Real.pi * B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun k p hp => ?_⟩
  let r := ((k : ℕ) : ℝ) * ‖p‖
  have hr : 0 ≤ r := by dsimp [r]; positivity
  rw [mul_min_of_nonneg _ _ hC.le]
  apply le_min
  · have hzero : HasSum (heightTestWeight k F) 0 := hF₀ ▸ heightTestWeight_hasSum k hF
    have hzeroC := Complex.ofRealCLM.hasSum hzero
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero] at hzeroC
    have hsum : Summable (fun x : Site => (heightTestWeight k F x : ℂ) * heightTestPhase p x) :=
      Summable.of_norm (by simpa [norm_mul, heightTestPhase_norm_one] using
        heightTestWeight_norm_summable k hF)
    have hs := hsum.hasSum.sub hzeroC
    have he (x : Site) : ((heightTestWeight k F x : ℂ) * heightTestPhase p x -
      (heightTestWeight k F x : ℂ)) =
        (heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1) := by ring
    have hs' : HasSum (fun x : Site => (heightTestWeight k F x : ℂ) *
        (heightTestPhase p x - 1)) (heightTestFourier k F p) := by
      simpa only [he, sub_zero, heightTestFourier] using hs
    have hm := heightTestWeight_firstMoment k F
    have hle (x : Site) : ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ ≤
        ‖p‖ * (heightSiteSize x * ‖heightTestWeight k F x‖) := by
      rw [norm_mul, Complex.norm_real]
      calc
        _ ≤ ‖heightTestWeight k F x‖ * (‖p‖ * heightSiteSize x) :=
          mul_le_mul_of_nonneg_left (heightTestPhase_chord_le p x) (norm_nonneg _)
        _ = _ := by ring
    have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hm.1.mul_left ‖p‖)
    rw [← hs'.tsum_eq]
    calc
      _ ≤ ∑' x, ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ :=
        norm_tsum_le_tsum_norm hn
      _ ≤ ∑' x, ‖p‖ * (heightSiteSize x * ‖heightTestWeight k F x‖) :=
        hn.tsum_le_tsum hle (hm.1.mul_left ‖p‖)
      _ ≤ ‖p‖ * (2 * ((k : ℕ) : ℝ) * W) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hm.2 (norm_nonneg _)
      _ = (2 * W) * r := by dsimp [r]; ring
      _ ≤ C * r := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hB]) hr
  · by_cases hr₁ : r ≤ 1
    · have hnorm : ‖heightTestFourier k F p‖ ≤ L := by
        rw [heightTestFourier_as_integral k hF]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp [L, heightTestPhase_norm_one]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ L * 2 := mul_le_mul hnorm (by linarith) (by positivity) hL
        _ ≤ C := by dsimp [C]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hB]
    · obtain ⟨i, hi⟩ := heightTestCoordinate_large p
      have hb₁ := heightTestFourier_translate_mul_bound k F p i
      have hb₂ := hdiff (heightCellStep k i) (by
        rw [heightCellStep_norm]
        exact (inv_le_one₀ (by positivity)).mpr (by exact_mod_cast k.property))
      rw [norm_mul] at hb₁
      rw [heightCellStep_norm] at hb₂
      have hphase : ‖p‖ / Real.pi ≤ ‖Complex.exp (Complex.I * (p i : ℂ)) - 1‖ := by
        refine le_trans ?_ (heightTestExpFactor_lower (p i) (hp i))
        calc
          _ = (2 / Real.pi) * (‖p‖ / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
      have hb := (mul_le_mul_of_nonneg_right hphase (norm_nonneg _)).trans (hb₁.trans hb₂)
      have hk : 0 < ((k : ℕ) : ℝ) := by positivity
      have hh : r * ‖heightTestFourier k F p‖ ≤ Real.pi * B := by
        apply (le_div_iff₀ hk).mp at hb
        have hh := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
        dsimp [r]
        convert hh using 1
        field_simp
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ 2 * (r * ‖heightTestFourier k F p‖) := by
          rw [mul_comm _ (1 + _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [lt_of_not_ge hr₁]) (norm_nonneg _)
        _ ≤ 2 * (Real.pi * B) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ ≤ C := by dsimp [C]; linarith

end
end TiltedIsing.Impl.Height
end
