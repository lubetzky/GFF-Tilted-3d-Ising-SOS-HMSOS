-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.PinnedWindowEnergy
import all TiltedIsing.Impl.V2.PinnedWindowEnergy
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import TiltedIsing.Impl.V2.FejerBoxEnergy
import all TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferPullback
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCentering
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ContDiff BigOperators ENNReal
open Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

/-- After a fixed invertible linear chart, the squared pinned pairings are integrable
and their expected box energies grow logarithmically, uniformly in the lattice scale. -/
theorem pinnedWindowEnergy_chart_le (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hroot : ∀ᵐ f ∂(μ : Measure (ℤ × ℤ → ℤ)), coefficientRgCenteredHeight μ 0 f = 0)
    (hstat : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)))
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2)
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1)
    {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) :
    (∀ (k : ℕ+) (i : (ℤ × ℤ) × Bool), Integrable (fun h ↦
      (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode 0 ψ χ j i (B u)) h) ^ 2)
      (μ : Measure (ℤ × ℤ → ℤ))) ∧
    ∃ C : ℝ, ∀ (k : ℕ+) (N : ℕ),
      ∑ m ∈ fejerBoxModes N, ∑ d : Bool,
        ∫ h, (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (fun u ↦ pinnedMode 0 ψ χ j (m, d) (B u)) h) ^ 2
          ∂(μ : Measure (ℤ × ℤ → ℤ)) ≤ C * (1 + Real.log ((N : ℝ) + 1)) := by
  classical
  let ℓ : ℝ := 4 * ((j : ℝ) + 2)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  let e := coordinateChangeEuclideanProductMeasurableEquiv
  let S := fejerBox ℓ
  let W := e ⁻¹' S
  let c := |LinearMap.det B.toLinearMap|⁻¹
  have hc : 0 < c := by
    dsimp [c]
    apply inv_pos.mpr
    rw [abs_pos, ← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det B)
  let ψB : Plane → ℝ := fun u => c⁻¹ * ψ (B u)
  have hBc : Continuous B := B.toContinuousLinearEquiv.continuous
  have hBic : Continuous B.symm := B.symm.toContinuousLinearEquiv.continuous
  have hψBc : Continuous ψB := continuous_const.mul (hψ.continuous.comp hBc)
  have hψBcs : HasCompactSupport ψB :=
    compactSupport_of_zero_outside (hψc.isCompact.image hBic) (fun u hu => by
      have hz : B u ∉ tsupport ψ := fun h => hu ⟨B u, h, B.symm_apply_apply u⟩
      simp [ψB, image_eq_zero_of_notMem_tsupport hz])
  have hψB1 : ∫ u, ψB u = 1 := by
    rw [show (∫ u, ψB u) = c⁻¹ * ∫ u, ψ (B u) from integral_const_mul _ _,
      hmsos_integral_linearEquiv_comp B ψ, hψ1]
    simpa only [c, mul_one] using inv_mul_cancel₀ hc.ne'
  let T := e.symm '' (Icc (-(ℓ / 2)) (ℓ / 2) ×ˢ Icc (-(ℓ / 2)) (ℓ / 2))
  have hT : IsCompact T := (isCompact_Icc.prod isCompact_Icc).image continuous_fromProduct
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
  obtain ⟨M, hM, hχM⟩ := compactSupport_bound (hχ j).1.continuous hcχ
  let TB := B.symm '' T
  have hTB : IsCompact TB := hT.image hBic
  obtain ⟨R, hR, hRT⟩ := (hTB.union hψBcs.isCompact).isBounded.exists_pos_norm_lt
  let D := Metric.ball (0 : Plane) R
  let ν := (volume : Measure Plane).restrict D
  have hTBD : TB ⊆ D := fun u hu => by
    simpa only [D, Metric.mem_ball, dist_zero_right] using hRT u (Or.inl hu)
  have hψBD (u : Plane) (hu : u ∉ D) : ψB u = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hu (by simpa only [D, Metric.mem_ball, dist_zero_right] using hRT u (Or.inr hs))
  let φ := χ j ∘ e.symm
  have hφm : Measurable φ := (hχ j).1.continuous.measurable.comp e.symm.measurable
  have hφM (u : ℝ × ℝ) : |φ u| ≤ M := hχM _
  have hφS (u : ℝ × ℝ) (hu : u ∉ S) : φ u = 0 :=
    hχW _ (by simpa [W] using hu)
  let g (f : ℝ × ℝ → ℝ) (u : Plane) := f (e (B u))
  have hgTB (f : ℝ × ℝ → ℝ) (hf : ∀ u ∉ S, f u = 0) (u : Plane) (hu : u ∉ TB) :
      g f u = 0 :=
    hf _ (fun h => hu ⟨B u, hWT h, B.symm_apply_apply u⟩)
  let mode (i : (ℤ × ℤ) × Bool) (u : ℝ × ℝ) := φ u * fejerBoxMode ℓ i.1 i.2 u
  have hmode (i : (ℤ × ℤ) × Bool) (u : Plane) : mode i (e u) = windowMode χ j i u := by
    have hp : fejerBoxPhase ℓ i.1 (e u) =
        2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / ℓ := by
      change (2 * Real.pi / ℓ) * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) = _
      ring
    rcases i with ⟨m, d⟩
    cases d <;> simp [mode, φ, fejerBoxMode, hp, windowMode, ℓ]
  have hmodeM (i : (ℤ × ℤ) × Bool) (u : ℝ × ℝ) : |mode i u| ≤ M := by
    have hh : |fejerBoxMode ℓ i.1 i.2 u| ≤ 1 := by
      unfold fejerBoxMode
      split
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    change |φ u * fejerBoxMode ℓ i.1 i.2 u| ≤ M
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by simpa using hφM u)
  have hmodeS (i : (ℤ × ℤ) × Bool) (u : ℝ × ℝ) (hu : u ∉ S) : mode i u = 0 := by
    simp [mode, hφS u hu]
  have hmodeC (i : (ℤ × ℤ) × Bool) : Continuous (g (mode i)) := by
    have hp : Continuous (fun u : Plane =>
        2 * Real.pi * ((i.1.1 : ℝ) * (B u) 0 + (i.1.2 : ℝ) * (B u) 1) / ℓ) :=
      (show Continuous (fun u : Plane =>
        2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / ℓ) by fun_prop).comp hBc
    simp only [g, hmode]
    rcases i with ⟨m, d⟩
    cases d
    · exact ((hχ j).1.continuous.comp hBc).mul (Real.continuous_cos.comp hp)
    · exact ((hχ j).1.continuous.comp hBc).mul (Real.continuous_sin.comp hp)
  have hpin (i : (ℤ × ℤ) × Bool) :
      (fun u => pinnedMode 0 ψ χ j i (B u)) =
        fun u => g (mode i) u - (∫ v, g (mode i) v) * ψB u := by
    have hi : (∫ v, g (mode i) v) = c * ∫ v, windowMode χ j i v := by
      simpa only [g, hmode] using hmsos_integral_linearEquiv_comp B (windowMode χ j i)
    funext u
    rw [hi]
    simp only [pinnedMode, modeWeight, neg_zero, zero_div, Real.rpow_zero, one_mul, g, hmode, ψB]
    field_simp [hc.ne']
  refine ⟨?_, ?_⟩
  · intro k i
    have hgc := compactSupport_of_zero_outside hTB (hgTB _ (hmodeS i))
    rw [hpin]
    exact integral_sq_pairing μ (height_memLp_two μ σ L hvar) k
      (((hmodeC i).integrable_of_hasCompactSupport hgc).sub
        ((hψBc.integrable_of_hasCompactSupport hψBcs).const_mul _))
      (hgc.sub (hψBcs.mul_left (f := fun _ => ∫ v, g (mode i) v)))
  obtain ⟨C, hC, hK⟩ := pinnedVariogram_on_ball μ σ L hroot hstat hvar hR
    hψBc hψBcs hψB1 hψBD
  let P := max 1 ‖B.toContinuousLinearEquiv.toContinuousLinearMap‖
  have hP : 1 ≤ P := le_max_left _ _
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hdist (u v : ℝ × ℝ) :
      ‖e.symm u - e.symm v‖ = Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change Real.sqrt (‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2) = _
    simp [Real.norm_eq_abs]
  let q (u : ℝ × ℝ) := B.symm (e.symm u)
  have hqD (u : ℝ × ℝ) (hu : u ∈ S) : q u ∈ D :=
    hTBD ⟨e.symm u, hWT (by simpa [W] using hu), rfl⟩
  have hql (u v : ℝ × ℝ) (huv : u ≠ v) :
      1 + max 0 (Real.log ‖q u - q v‖⁻¹) ≤ (1 + Real.log P) * fejerBoxLog (u - v) := by
    have ha : 0 < ‖q u - q v‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => huv (e.symm.injective (B.symm.injective h))))
    have hb : 0 < ‖e.symm u - e.symm v‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => huv (e.symm.injective h)))
    have hab : ‖e.symm u - e.symm v‖ ≤ P * ‖q u - q v‖ := by
      calc
        _ = ‖B.toContinuousLinearEquiv.toContinuousLinearMap (q u - q v)‖ := by
          change _ = ‖B (q u - q v)‖
          rw [map_sub]
          simp [q]
        _ ≤ _ := (B.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)
    have hlog : Real.log ‖q u - q v‖⁻¹ ≤ Real.log P + Real.log ‖e.symm u - e.symm v‖⁻¹ := by
      rw [Real.log_inv, Real.log_inv]
      have hh := Real.log_le_log hb hab
      rw [Real.log_mul hP₀.ne' ha.ne'] at hh
      linarith
    have hlogP := Real.log_nonneg hP
    have hmax : max 0 (Real.log ‖q u - q v‖⁻¹) ≤
        Real.log P + max 0 (Real.log ‖e.symm u - e.symm v‖⁻¹) :=
      max_le (add_nonneg hlogP (le_max_left _ _))
        (hlog.trans (add_le_add_right (le_max_right _ _) _))
    change _ ≤ (1 + Real.log P) * (1 + max 0 (Real.log
      (Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2))⁻¹))
    rw [← hdist]
    nlinarith [mul_nonneg hlogP (le_max_left 0 (Real.log ‖e.symm u - e.symm v‖⁻¹))]
  obtain ⟨A, _, hfejer⟩ := fejerBoxEnergy_le ℓ hℓ
  let C' := c ^ 2 * C * (1 + Real.log P)
  refine ⟨A * C' * M ^ 2, fun k N => ?_⟩
  obtain ⟨K, hmK, hiK, hsK, hbK, hquad⟩ := hK k
  let K' (z : (ℝ × ℝ) × (ℝ × ℝ)) := c ^ 2 * K (q z.1, q z.2)
  have hrepr (f : ℝ × ℝ → ℝ) (hfm : Measurable f) (hfb : ∃ b : ℝ, ∀ u, |f u| ≤ b)
      (hfs : ∀ u ∉ S, f u = 0) :
      fejerBoxForm ℓ K' f =
        ∫ h, (testPairing (μ : Measure Height) k
          (fun u => g f u - (∫ v, g f v) * ψB u) h) ^ 2 ∂(μ : Measure Height) := by
    obtain ⟨b, hb⟩ := hfb
    have hgm : Measurable (g f) := hfm.comp (e.measurable.comp hBc.measurable)
    have hgb (u : Plane) : ‖g f u‖ ≤ b := hb _
    have hgD (u : Plane) (hu : u ∉ D) : g f u = 0 :=
      hgTB f hfs u (fun h => hu (hTBD h))
    have hgc := compactSupport_of_zero_outside hTB (hgTB f hfs)
    rw [hquad (g f) hgm ⟨b, hgb⟩ hgc hgD]
    have hi : Integrable (fun z : Plane × Plane => (g f z.1 * g f z.2) * K z) (ν.prod ν) :=
      hiK.bdd_mul ((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          change ‖g f z.1 * g f z.2‖ ≤ b * b
          rw [norm_mul]
          exact mul_le_mul (hgb z.1) (hgb z.2) (norm_nonneg (g f z.2))
            ((norm_nonneg (g f z.1)).trans (hgb z.1)))
    let F (x y : Plane) := f (e x) * f (e y) * K (B.symm x, B.symm y)
    have hfull :
        (∫ z, g f z.1 * g f z.2 * K z ∂(ν.prod ν)) = ∫ x, ∫ y, F (B x) (B y) := by
      rw [integral_prod _ hi]
      apply Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_))
      · apply integral_congr_ae
        filter_upwards [] with x
        apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)).trans
        · apply integral_congr_ae
          filter_upwards [] with y
          simp [F, g]
        · simp [hgD y hy]
      · simp [hgD x hx]
    rw [hfull, hmsos_integral_double_linearEquiv_comp B F]
    have hmp : MeasurePreserving e volume volume :=
      coordinateChangeEuclideanProduct_measurePreserving
    have hcompose (x : Plane) :
        (∫ y, F x y) = ∫ v : ℝ × ℝ, f (e x) * f v * K (B.symm x, q v) := by
      simpa only [F, q, e.symm_apply_apply] using hmp.integral_comp e.measurableEmbedding
        (fun v : ℝ × ℝ => f (e x) * f v * K (B.symm x, q v))
    simp_rw [hcompose]
    rw [show (∫ x : Plane, ∫ v : ℝ × ℝ, f (e x) * f v * K (B.symm x, q v)) =
        (∫ u : ℝ × ℝ, ∫ v : ℝ × ℝ, f u * f v * K (q u, q v)) from by
      simpa only [q, e.symm_apply_apply] using hmp.integral_comp e.measurableEmbedding
        (fun u : ℝ × ℝ => ∫ v : ℝ × ℝ, f u * f v * K (q u, q v))]
    change fejerBoxForm ℓ K' f = c ^ 2 * _
    simp_rw [fejerBoxForm, K', show ∀ (x y z : ℝ), x * y * (c ^ 2 * z) = c ^ 2 * (x * y * z)
      from fun x y z => by ring, integral_const_mul]
    congr 1
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => ?_)).trans
    · apply integral_congr_ae
      filter_upwards [] with u
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by simp [hfs v hv])
    · simp [hfs u hu]
  have hqm : Measurable q := hBic.measurable.comp e.symm.measurable
  have hKm : Measurable K' :=
    measurable_const.mul (hmK.comp ((hqm.comp measurable_fst).prodMk (hqm.comp measurable_snd)))
  have hform := hfejer C' M φ K' hM hφm hφM hφS (hKm.comp measurable_subtype_coe)
    (fun u _ v _ => congrArg (fun a => c ^ 2 * a) (hsK (q u) (q v)))
    (fun f hf hfb hfs => by rw [hrepr f hf hfb hfs]; exact integral_nonneg fun _ => sq_nonneg _)
    (fun u hu v hv huv => by
      have hh := hbK (q u) (hqD u hu) (q v) (hqD v hv)
        (fun h => huv (e.symm.injective (B.symm.injective h)))
      change |c ^ 2 * K (q u, q v)| ≤ _
      rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
      calc
        _ ≤ c ^ 2 * (C * (1 + max 0 (Real.log ‖q u - q v‖⁻¹))) :=
          mul_le_mul_of_nonneg_left hh (sq_nonneg c)
        _ ≤ c ^ 2 * (C * ((1 + Real.log P) * fejerBoxLog (u - v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hql u v huv) hC) (sq_nonneg c)
        _ = _ := by dsimp [C']; ring) N
  convert hform using 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro d _
  rw [hpin]
  have hfm' : Measurable (mode (m, d)) := by
    have heq (u : ℝ × ℝ) : g (mode (m, d)) (q u) = mode (m, d) u := by simp [q, g]
    rw [← funext heq]
    exact (hmodeC (m, d)).measurable.comp hqm
  exact (hrepr (mode (m, d)) hfm' ⟨M, hmodeM (m, d)⟩ (hmodeS (m, d))).symm

end TiltedIsing.V2
