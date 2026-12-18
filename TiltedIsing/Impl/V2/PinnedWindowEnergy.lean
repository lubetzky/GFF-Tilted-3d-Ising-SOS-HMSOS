-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.PinnedMode
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Impl.Probability.SeparatedIncrementVariance
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.V2.FejerBoxEnergyDefs
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
import TiltedIsing.Impl.V2.FejerBoxEnergy
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ContDiff BigOperators ENNReal
open Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

private theorem compactSupport_bound {f : Plane → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖f u‖ ≤ M := by
  obtain ⟨Q, hQ⟩ := hc.isCompact.bddAbove_image hf.norm.continuousOn
  refine ⟨max Q 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ tsupport f
  · exact (hQ (Set.mem_image_of_mem _ hu)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]
    exact le_max_right _ _

private theorem compactSupport_of_zero_outside {f : Plane → ℝ} {S : Set Plane}
    (hS : IsCompact S) (hf : ∀ u ∉ S, f u = 0) : HasCompactSupport f :=
  hS.of_isClosed_subset isClosed_closure
    (closure_minimal (fun u hu => by by_contra hn; exact hu (hf u hn)) hS.isClosed)

private theorem height_memLp_two (μ : ProbabilityMeasure Height)
    (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane)
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2) (LinearEquiv.refl ℝ Plane) L) :
    ∀ x, MemLp (coefficientRgCenteredHeight μ x) 2 (μ : Measure Height) := by
  obtain ⟨_, _, h⟩ := hvar
  intro x
  have hm : Measurable (coefficientRgCenteredHeight μ x) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_pi_apply x)
      |>.sub measurable_const
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (h x).1

private theorem integral_sq_pairing (μ : ProbabilityMeasure Height)
    (hk : ∀ x, MemLp (coefficientRgCenteredHeight μ x) 2 (μ : Measure Height))
    (k : ℕ+) {f : Plane → ℝ} (hi : Integrable f) (hc : HasCompactSupport f) :
    Integrable (fun h => (testPairing (μ : Measure Height) k f h) ^ 2) (μ : Measure Height) := by
  obtain ⟨A, _, _, hA⟩ := cellTest_weight_sums μ k f hi hc
  have hsum : MemLp (fun h => ∑ x ∈ A, heightTestWeight k f x *
      coefficientRgCenteredHeight μ x h) 2 (μ : Measure Height) := by
    exact memLp_finsetSum A (fun x _ => (hk x).const_mul (heightTestWeight k f x))
  exact ((memLp_two_iff_integrable_sq hsum.aestronglyMeasurable).1 hsum).congr
    (Filter.Eventually.of_forall fun h => by dsimp only; rw [hA])

private theorem centeredIncrement_sq_translate (μ : ProbabilityMeasure Height)
    (hk : ∀ x, MemLp (coefficientRgCenteredHeight μ x) 2 (μ : Measure Height))
    (hs : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure Height) (fun h x => (h x : ℝ))) (x y : ℤ × ℤ) :
    (∫ h, (coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ y h) ^ 2
      ∂(μ : Measure Height)) =
    ∫ h, (coefficientRgCenteredHeight μ (x - y) h - coefficientRgCenteredHeight μ 0 h) ^ 2
      ∂(μ : Measure Height) := by
  let m (z : ℤ × ℤ) := ∫ h : Height, (h z : ℝ) ∂(μ : Measure Height)
  have hi (z : ℤ × ℤ) : Integrable (fun h : Height => (h z : ℝ)) (μ : Measure Height) := by
    have h := Integrable.add
      (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hk z))
      (integrable_const (μ := (μ : Measure Height)) (m z))
    have heq (f : Height) : coefficientRgCenteredHeight μ z f + m z = (f z : ℝ) :=
      sub_add_cancel _ _
    exact h.congr (Filter.Eventually.of_forall heq)
  have he := hs 1 y (fun _ => x - y) (fun _ => 0) (fun v => v 0) (measurable_pi_apply 0)
  simp only [sub_add_cancel, zero_add] at he
  rw [integral_sub (hi x) (hi y), integral_sub (hi (x - y)) (hi 0)] at he
  change m x - m y = m (x - y) - m 0 at he
  let F (v : Fin 1 → ℝ) := (v 0 - (m (x - y) - m 0)) ^ 2
  have hF : Measurable F := ((measurable_pi_apply 0).sub measurable_const).pow_const 2
  convert hs 1 y (fun _ => x - y) (fun _ => 0) F hF using 1 <;>
    congr 1 <;> funext h <;> simp only [F, sub_add_cancel, zero_add, coefficientRgCenteredHeight] <;>
    apply congrArg (fun a : ℝ => a ^ 2) <;> dsimp [m] at he <;> linarith

private theorem integral_centered_compact_test (ν : Measure Plane) {D : Set Plane}
    (hν : ν = volume.restrict D) {ψ f : Plane → ℝ}
    (hψ : Integrable ψ) (hψ1 : ∫ u, ψ u = 1) (hψc : HasCompactSupport ψ)
    (hf : Integrable f) (hfc : HasCompactSupport f)
    (hψD : ∀ u ∉ D, ψ u = 0) (hfD : ∀ u ∉ D, f u = 0) :
    let F (u : Plane) := f u - (∫ v, f v ∂ν) * ψ u
    Integrable F ∧ HasCompactSupport F ∧ (∫ u, F u) = 0 ∧ ∀ u ∉ D, F u = 0 := by
  let c := ∫ v, f v ∂ν
  have hc : c = ∫ v, f v := by
    change (∫ v, f v ∂ν) = _
    rw [hν]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hfD
  refine ⟨hf.sub (hψ.const_mul c), hfc.sub (hψc.mul_left (f := fun _ => c)), ?_, ?_⟩
  · change (∫ u, f u - c * ψ u) = 0
    rw [integral_sub hf (hψ.const_mul c), integral_const_mul, hψ1, mul_one, hc, sub_self]
  · intro u hu
    simp [hfD u hu, hψD u hu]

private theorem pinnedVariogram_on_ball (μ : ProbabilityMeasure Height) (σ : ℝ)
    (L : Plane ≃ₗ[ℝ] Plane)
    (hroot : ∀ᵐ f ∂(μ : Measure Height), coefficientRgCenteredHeight μ 0 f = 0)
    (hstat : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure Height) (fun h x => (h x : ℝ)))
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2) (LinearEquiv.refl ℝ Plane) L)
    {R : ℝ} (hR : 0 < R) {ψ : Plane → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1) (hψD : ∀ u ∉ Metric.ball 0 R, ψ u = 0) :
    let D := Metric.ball (0 : Plane) R
    let ν := (volume : Measure Plane).restrict D
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+, ∃ K : Plane × Plane → ℝ,
      Measurable K ∧ Integrable K (ν.prod ν) ∧
      (∀ u v, K (u, v) = K (v, u)) ∧
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v →
        |K (u, v)| ≤ C * (1 + max 0 (Real.log ‖u - v‖⁻¹))) ∧
      ∀ f : Plane → ℝ, Measurable f → (∃ B : ℝ, ∀ u, ‖f u‖ ≤ B) →
        HasCompactSupport f → (∀ u ∉ D, f u = 0) →
        (∫ h, (testPairing (μ : Measure Height) k (fun u => f u - (∫ v, f v) * ψ u) h) ^ 2
          ∂(μ : Measure Height)) = ∫ z, f z.1 * f z.2 * K z ∂(ν.prod ν) := by
  intro D ν
  let AD := LinearEquiv.refl ℝ Plane
  let a := σ ^ 2 / (Real.pi * |LinearMap.det AD.toLinearMap|)
  have ha : 0 ≤ a := by positivity
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M, hM, hψM⟩ := compactSupport_bound hψ hψc
  obtain ⟨B, hB, hrow⟩ := scaledHeightVariogram_rowBound_of_logHeightVariance
    μ (σ ^ 2) (sq_nonneg _) AD L hvar R hR
  obtain ⟨G, hG, hlog⟩ := scaledHeightVariogram_log_bound_of_logHeightVariance
    μ (σ ^ 2) (sq_nonneg _) AD L hvar (2 * R) (by positivity)
  obtain ⟨_, _, hsq⟩ := scaledHeightVariogram_squareKernelBound_of_logHeightVariance
    μ (σ ^ 2) (sq_nonneg _) AD L hvar R hR
  let E := M * B
  let H := ν.real Set.univ * (M * E)
  have hE : 0 ≤ E := mul_nonneg hM hB
  have hH : 0 ≤ H := mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hM hE)
  have hlog0 : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  refine ⟨G + a * (1 + Real.log (2 * R + 1)) + 2 * E + H,
    by positivity, fun k => ?_⟩
  let c := a * Real.log ((k : ℕ) : ℝ)
  let V (x : ℤ × ℤ) := ∫ h, (coefficientRgCenteredHeight μ x h) ^ 2 ∂(μ : Measure Height)
  let J (z : Plane × Plane) := V (heightSpectralCellSite k z.1 - heightSpectralCellSite k z.2) - c
  have hmJ : Measurable J :=
    ((measurable_of_countable V).comp (((measurable_heightSpectralCellSite k).comp measurable_fst).sub
      ((measurable_heightSpectralCellSite k).comp measurable_snd))).sub measurable_const
  have hiJ : Integrable J (ν.prod ν) :=
    ((memLp_two_iff_integrable_sq hmJ.aestronglyMeasurable).2 (hsq k).1).integrable (by norm_num)
  have hk := height_memLp_two μ σ L hvar
  have hstat' := centeredIncrement_sq_translate μ hk hstat
  have hv (u v : ℤ × ℤ) :
      V (u - v) = ∫ f, (coefficientRgCenteredHeight μ u f -
        coefficientRgCenteredHeight μ v f) ^ 2 ∂(μ : Measure Height) := by
    rw [hstat' u v]
    apply integral_congr_ae
    filter_upwards [hroot] with f hf
    rw [hf, sub_zero]
  have hsym (u v : Plane) : J (u, v) = J (v, u) := by
    change V (_ - _) - c = V (_ - _) - c
    rw [hv, hv]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun f => by ring
  let p u := ∫ v, ψ v * J (u, v) ∂ν
  let q := ∫ u, ψ u * p u ∂ν
  have hmp : Measurable p :=
    (((hψ.measurable.comp measurable_snd).mul hmJ).stronglyMeasurable.integral_prod_right').measurable
  have hp (u : Plane) (hu : u ∈ D) : |p u| ≤ E := by
    obtain ⟨hi, hb⟩ := hrow k u hu
    change Integrable (fun v => J (u, v)) ν at hi
    change (∫ v, ‖J (u, v)‖ ∂ν) ≤ B at hb
    calc
      |p u| ≤ ∫ v, ‖ψ v * J (u, v)‖ ∂ν := by
        rw [← Real.norm_eq_abs (p u)]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ v, M * ‖J (u, v)‖ ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hi.norm.const_mul M) (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hψM v) (norm_nonneg _)
      _ ≤ E := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hM
  have hq : |q| ≤ H := by
    calc
      |q| ≤ ∫ u, ‖ψ u * p u‖ ∂ν := by
        rw [← Real.norm_eq_abs q]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Plane, M * E ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) ?_
        filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_ball] with u hu
        rw [norm_mul]
        exact mul_le_mul (hψM u) (hp u hu) (norm_nonneg _) hM
      _ = H := by simp [integral_const, smul_eq_mul, H]
  let K (z : Plane × Plane) := -(1 / 2 : ℝ) * (J z - p z.1 - p z.2 + q)
  have hmK : Measurable K :=
    (((hmJ.sub (hmp.comp measurable_fst)).sub (hmp.comp measurable_snd)).add
      measurable_const).const_mul _
  have hip : Integrable p ν :=
    (integrable_const E).mono' hmp.aestronglyMeasurable
      ((ae_restrict_mem (μ := volume) (s := D) measurableSet_ball).mono hp)
  have hiK : Integrable K (ν.prod ν) :=
    (((hiJ.sub (hip.comp_fst ν)).sub (hip.comp_snd ν)).add (integrable_const q)).const_mul _
  refine ⟨K, hmK, hiK, fun u v => by simp only [K, hsym u v]; ring, ?_, ?_⟩
  · intro u hu v hv huv
    have hdist : ‖u - v‖ ≤ 2 * R := by
      rw [Metric.mem_ball, dist_zero_right] at hu hv
      exact (norm_sub_le _ _).trans (by linarith)
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    let l := max 0 (Real.log ‖u - v‖⁻¹)
    have hl : 0 ≤ l := le_max_left _ _
    have hlog' : |Real.log ‖u - v‖| ≤ Real.log (2 * R + 1) + l := by
      apply abs_le.mpr
      have hupper := Real.log_le_log hpos (show ‖u - v‖ ≤ 2 * R + 1 by linarith)
      have hlower : -Real.log ‖u - v‖ ≤ l := by
        rw [← Real.log_inv]
        exact le_max_right _ _
      have hn : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
      constructor <;> linarith
    have hJ := (hlog k u v huv hdist).trans (add_le_add (le_refl G)
      (mul_le_mul_of_nonneg_left hlog' ha))
    change |J (u, v)| ≤ _ at hJ
    calc
      |K (u, v)| ≤ |J (u, v)| + |p u| + |p v| + |q| := by
        change |-(1 / 2 : ℝ) * (J (u, v) - p u - p v + q)| ≤ _
        rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        linarith [abs_add_le (J (u, v) - p u - p v) q,
          abs_sub (J (u, v) - p u) (p v), abs_sub (J (u, v)) (p u),
          abs_nonneg (J (u, v) - p u - p v + q)]
      _ ≤ G + a * (Real.log (2 * R + 1) + l) + E + E + H := by
        linarith [hp u hu, hp v hv]
      _ ≤ (G + a * (1 + Real.log (2 * R + 1)) + 2 * E + H) * (1 + l) := by
        nlinarith [mul_nonneg hG hl, mul_nonneg (mul_nonneg ha hlog0) hl,
          mul_nonneg hE hl, mul_nonneg hH hl]
  · intro f hfm ⟨N, hN⟩ hfc hfD
    have hfν : Integrable f ν := (integrable_const N).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall hN)
    have hf : Integrable f := (integrableOn_iff_integrable_of_support_subset
      (fun u hu => by by_contra hd; exact hu (hfD u hd))).1 hfν
    let I := ∫ v, f v ∂ν
    have hI : I = ∫ v, f v := setIntegral_eq_integral_of_forall_compl_eq_zero hfD
    let F (u : Plane) := f u - I * ψ u
    obtain ⟨hF, hFc, hF₀, hFD⟩ := integral_centered_compact_test ν rfl
      (hψ.integrable_of_hasCompactSupport hψc) hψ1 hψc hf hfc hψD hfD
    change ∀ u ∉ D, F u = 0 at hFD
    have hinc (x y : ℤ × ℤ) :=
      (memLp_two_iff_integrable_sq ((hk x).sub (hk y)).aestronglyMeasurable).1
        ((hk x).sub (hk y))
    rw [← hI, cellTestVariance_eq_integral_variogram_of_stationaryIncrements
      μ hroot k F hF hFc hF₀ hinc hstat' c]
    change -(1 / 2 : ℝ) * (∫ z, F z.1 * F z.2 * J z ∂((volume : Measure Plane).prod volume)) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D ×ˢ D) (fun z hz => by
      by_cases hu : z.1 ∈ D
      · rw [hFD _ (fun hv => hz ⟨hu, hv⟩), mul_zero, zero_mul]
      · rw [hFD _ hu, zero_mul, zero_mul]), ← Measure.prod_restrict]
    simp only [F, I]
    rw [integral_centeredTest_eq_pinnedKernel ν J hiJ hsym f ψ hfm hψ.measurable N M hN hψM,
      ← integral_const_mul]
    congr 1
    funext z
    dsimp [K]
    ring

/-- The expected squared pinned Fourier coefficients have logarithmic box growth,
uniformly in the lattice scale. -/
theorem pinnedWindowEnergy_le (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hroot : ∀ᵐ f ∂(μ : Measure (ℤ × ℤ → ℤ)), coefficientRgCenteredHeight μ 0 f = 0)
    (hstat : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)))
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2)
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1)
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) :
    (∀ (k : ℕ+) (i : (ℤ × ℤ) × Bool), Integrable (fun h ↦
      (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode 0 ψ χ j i) h) ^ 2)
      (μ : Measure (ℤ × ℤ → ℤ))) ∧
    ∃ C : ℝ, ∀ (k : ℕ+) (N : ℕ),
      ∑ m ∈ fejerBoxModes N, ∑ d : Bool,
        ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode 0 ψ χ j (m, d)) h) ^ 2
          ∂(μ : Measure (ℤ × ℤ → ℤ)) ≤ C * (1 + Real.log ((N : ℝ) + 1)) := by
  classical
  let ℓ : ℝ := 4 * ((j : ℝ) + 2)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let S := fejerBox ℓ
  let W := e ⁻¹' S
  let T := e.symm '' (Icc (-(ℓ / 2)) (ℓ / 2) ×ˢ Icc (-(ℓ / 2)) (ℓ / 2))
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image continuous_fromProduct
  have hW : MeasurableSet W := (measurableSet_Ioo.prod measurableSet_Ioo).preimage e.measurable
  have hWT : W ⊆ T := by
    intro u hu
    exact ⟨e u, ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩, e.symm_apply_apply u⟩
  have hχW (u : Plane) (hu : u ∉ W) : χ j u = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hh := (hχ j).2.2 hs
    apply hu
    change (u 0, u 1) ∈ fejerBox ℓ
    have h0 := abs_lt.mp (hh 0)
    have h1 := abs_lt.mp (hh 1)
    exact ⟨⟨by dsimp [ℓ]; linarith, by dsimp [ℓ]; linarith⟩,
      ⟨by dsimp [ℓ]; linarith, by dsimp [ℓ]; linarith⟩⟩
  have hcχ : HasCompactSupport (χ j) :=
    compactSupport_of_zero_outside hT (fun u hu => hχW u (fun h => hu (hWT h)))
  obtain ⟨B, hB, hχB⟩ := compactSupport_bound (hχ j).1.continuous hcχ
  obtain ⟨R, hR, hRT⟩ := (hT.union hψc.isCompact).isBounded.exists_pos_norm_lt
  let D := Metric.ball (0 : Plane) R
  let ν := (volume : Measure Plane).restrict D
  have hWD : W ⊆ D := fun u hu => by
    simpa only [D, Metric.mem_ball, dist_zero_right] using hRT u (Or.inl (hWT hu))
  have hψD (u : Plane) (hu : u ∉ D) : ψ u = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hu (by simpa only [D, Metric.mem_ball, dist_zero_right] using hRT u (Or.inr hs))
  have he (u : Plane) : e u = (u 0, u 1) := rfl
  have hfW (i : (ℤ × ℤ) × Bool) (u : Plane) (hu : u ∉ W) : windowMode χ j i u = 0 := by
    simp [windowMode, hχW u hu]
  have hfm (i : (ℤ × ℤ) × Bool) : Measurable (windowMode χ j i) := by
    have hphase : Continuous (fun u : Plane =>
        2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / ℓ) := by fun_prop
    rcases i with ⟨m, d⟩
    cases d
    · exact (hχ j).1.continuous.measurable.mul (Real.continuous_cos.comp hphase).measurable
    · exact (hχ j).1.continuous.measurable.mul (Real.continuous_sin.comp hphase).measurable
  have hfc (i : (ℤ × ℤ) × Bool) : HasCompactSupport (windowMode χ j i) :=
    compactSupport_of_zero_outside hT (fun u hu => hfW i u (fun h => hu (hWT h)))
  have hfB (i : (ℤ × ℤ) × Bool) (u : Plane) : ‖windowMode χ j i u‖ ≤ B := by
    rw [windowMode, norm_mul]
    have hb : ‖(if i.2 then Real.sin else Real.cos)
        (2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / ℓ)‖ ≤ 1 := by
      split <;> simp only [Real.norm_eq_abs, Real.abs_sin_le_one, Real.abs_cos_le_one]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by simpa using hχB u)
  have hpin (i : (ℤ × ℤ) × Bool) :
      pinnedMode 0 ψ χ j i = fun u => windowMode χ j i u - (∫ v, windowMode χ j i v) * ψ u := by
    funext u
    simp [pinnedMode, modeWeight]
  refine ⟨?_, ?_⟩
  · intro k i
    have hi : Integrable (windowMode χ j i) :=
      (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1
        ((integrableOn_const (hfc i).isCompact.measure_lt_top.ne (C := B)).mono'
          (hfm i).aestronglyMeasurable (Filter.Eventually.of_forall (hfB i)))
    rw [hpin]
    exact integral_sq_pairing μ (height_memLp_two μ σ L hvar) k
      (hi.sub ((hψ.continuous.integrable_of_hasCompactSupport hψc).const_mul _))
      ((hfc i).sub (hψc.mul_left (f := fun _ => ∫ v, windowMode χ j i v)))
  obtain ⟨C, hC, hK⟩ := pinnedVariogram_on_ball μ σ L hroot hstat hvar hR
    hψ.continuous hψc hψ1 hψD
  obtain ⟨A, _, hfejer⟩ := fejerBoxEnergy_le ℓ hℓ
  refine ⟨A * C * B ^ 2, fun k N => ?_⟩
  obtain ⟨K, hmK, hiK, hsK, hbK, hquad⟩ := hK k
  let ep := e.prodCongr e
  let K' := K ∘ ep.symm
  let φ := χ j ∘ e.symm
  have hφm : Measurable φ := (hχ j).1.continuous.measurable.comp e.symm.measurable
  have hφB (u : ℝ × ℝ) : |φ u| ≤ B := hχB _
  have hφS (u : ℝ × ℝ) (hu : u ∉ S) : φ u = 0 :=
    hχW _ (by simpa [W] using hu)
  have hdist (u v : ℝ × ℝ) :
      ‖e.symm u - e.symm v‖ = Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change Real.sqrt (‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) = _
    simp [Real.norm_eq_abs]
  have hmp := coordinateChangeEuclideanProduct_measurePreserving.restrict_preimage
    (s := S) (measurableSet_Ioo.prod measurableSet_Ioo)
  have hrepr (f : ℝ × ℝ → ℝ) (hfm : Measurable f) (hfb : ∃ b : ℝ, ∀ u, |f u| ≤ b)
      (hfs : ∀ u ∉ S, f u = 0) :
      fejerBoxForm ℓ K' f =
        ∫ h, (testPairing (μ : Measure Height) k (fun u => f (e u) - (∫ v, f (e v)) * ψ u) h) ^ 2
          ∂(μ : Measure Height) := by
    obtain ⟨b, hb⟩ := hfb
    let g := f ∘ e
    have hgm : Measurable g := hfm.comp e.measurable
    have hgb (u : Plane) : ‖g u‖ ≤ b := hb _
    have hgW (u : Plane) (hu : u ∉ W) : g u = 0 := hfs _ hu
    have hgc := compactSupport_of_zero_outside hT (f := g)
      (fun u hu => hgW u (fun h => hu (hWT h)))
    change fejerBoxForm ℓ K' f =
      ∫ h, (testPairing (μ : Measure Height) k (fun u => g u - (∫ v, g v) * ψ u) h) ^ 2
        ∂(μ : Measure Height)
    rw [hquad g hgm ⟨b, hgb⟩ hgc (fun u hu => hgW u (fun h => hu (hWD h)))]
    have hi : Integrable (fun z : Plane × Plane => (g z.1 * g z.2) * K z) (ν.prod ν) :=
      hiK.bdd_mul ((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          change ‖g z.1 * g z.2‖ ≤ b * b
          rw [norm_mul]
          exact mul_le_mul (hgb z.1) (hgb z.2) (norm_nonneg (g z.2))
            ((norm_nonneg (g z.1)).trans (hgb z.1)))
    let ρ := (volume : Measure Plane).restrict W
    have hρ : ρ.prod ρ ≤ ν.prod ν := Measure.prod_mono
      (Measure.restrict_mono hWD le_rfl) (Measure.restrict_mono hWD le_rfl)
    have heq : (∫ z, g z.1 * g z.2 * K z ∂(ρ.prod ρ)) =
        (∫ z, g z.1 * g z.2 * K z ∂(ν.prod ν)) := by
      simp only [ρ, ν, Measure.prod_restrict]
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_ball.prod measurableSet_ball)
        (Set.prod_mono hWD hWD)
      intro z hz
      by_cases h : z.1 ∈ W
      · rw [hgW _ (fun hz' => hz.2 ⟨h, hz'⟩), mul_zero, zero_mul]
      · rw [hgW _ h, zero_mul, zero_mul]
    rw [← heq]
    have hp := hmp.prod hmp
    have hxp : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => f z.1 * f z.2 * K' z)
        ((volume.restrict S).prod (volume.restrict S)) := by
      apply ((hp.symm ep).integrable_comp_of_integrable (hi.mono_measure hρ)).congr
      exact Filter.Eventually.of_forall fun z => by
        change g (e.symm z.1) * g (e.symm z.2) * K' z = _
        simp [g]
    rw [fejerBoxForm, ← integral_prod _ hxp, ← hp.integral_comp ep.measurableEmbedding]
    congr 1
    funext z
    change g z.1 * g z.2 * K (ep.symm (ep z)) = _
    rw [ep.symm_apply_apply]
  have hform := hfejer C B φ K' hB hφm hφB hφS
    ((hmK.comp ep.symm.measurable).comp measurable_subtype_coe)
    (fun u _ v _ => hsK (e.symm u) (e.symm v))
    (fun f hf hfb hfs => by rw [hrepr f hf hfb hfs]; exact integral_nonneg fun _ => sq_nonneg _)
    (fun u hu v hv huv => by
      have hh := hbK (e.symm u) (hWD (by simpa [W] using hu))
        (e.symm v) (hWD (by simpa [W] using hv)) (fun h => huv (e.symm.injective h))
      change |K (e.symm u, e.symm v)| ≤ C * (1 + max 0 (Real.log
        (Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2))⁻¹))
      rwa [hdist] at hh) N
  have hmode (m : ℤ × ℤ) (d : Bool) :
      (fun u : Plane => φ (e u) * fejerBoxMode ℓ m d (e u)) = windowMode χ j (m, d) := by
    funext u
    have hp : fejerBoxPhase ℓ m (e u) =
        2 * Real.pi * ((m.1 : ℝ) * u 0 + (m.2 : ℝ) * u 1) / ℓ := by
      rw [fejerBoxPhase, he]
      dsimp only
      ring
    cases d <;> simp [φ, fejerBoxMode, hp, windowMode, ℓ]
  convert hform using 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro d _
  have hmode0 (u : ℝ × ℝ) : |fejerBoxMode ℓ m d u| ≤ 1 := by
    cases d
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  let f (u : ℝ × ℝ) := φ u * fejerBoxMode ℓ m d u
  have hfcomp : f ∘ e = windowMode χ j (m, d) := hmode m d
  have hfm' : Measurable f := by
    have hh := (hfm (m, d)).comp e.symm.measurable
    rw [← hfcomp] at hh
    have heq : (f ∘ e) ∘ e.symm = f := funext fun u => congrArg f (e.apply_symm_apply u)
    rwa [heq] at hh
  have hw := hrepr f hfm' ⟨B, fun u => by
    dsimp only [f]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hmode0 u) (abs_nonneg _)).trans (by simpa using hφB u)⟩
    (fun u hu => by dsimp only [f]; rw [hφS u hu, zero_mul])
  change fejerBoxForm ℓ K' f =
    (∫ h, (testPairing (μ : Measure Height) k
      (fun u => (f ∘ e) u - (∫ v, (f ∘ e) v) * ψ u) h) ^ 2 ∂(μ : Measure Height)) at hw
  rw [hfcomp] at hw
  rw [hpin]
  exact hw.symm

end TiltedIsing.V2
