-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYNativeBound
import TiltedIsing.Impl.RG.GaussianUVYNativeLimitTransport
import TiltedIsing.Impl.RG.GaussianUVYWeightComparison
import TiltedIsing.Impl.RG.GaussianUVYCutoffDepth
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedIterated
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Measured limits from the native smoothed quadratic -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Pointwise Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem coefficient_lt_of_series_lt
    (γ : ℝ) (v : ℕ → ℝ≥0∞) (r : ℕ) (η : ℝ≥0∞)
    (h : (∑' k, ENNReal.ofReal (γ^k) * v k) < ENNReal.ofReal (γ^r) * η) :
    v r < η := by
  by_contra! hle
  have hr : ENNReal.ofReal (γ^r) * v r ≤ ∑' k, ENNReal.ofReal (γ^k) * v k :=
    ENNReal.le_tsum (f := fun k => ENNReal.ofReal (γ^k) * v k) r
  exact (not_lt_of_ge ((mul_le_mul' le_rfl hle).trans hr)) h

private theorem native_weight_one_le (κ : ℝ) (hκ : 0 ≤ κ) (x : ℝ × ℝ) :
    1 ≤ ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖) := by
  unfold referenceUV_edgeWeight
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
      (Real.one_le_exp (by positivity)))

private theorem packet8UV_eventually_admissible (D : AdaptedInfraredCutoffData) :
    ∀ᶠ N : ℤ in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius N := by
  let q := packet8UVLengthUnit D
  have hq : 0 < q := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hR : packet7InitialRadius D = 2 * q := by
    unfold packet7InitialRadius q packet8UVLengthUnit
    ring
  filter_upwards [eventually_ge_atTop ⌈Real.logb 2 q⌉] with N hN
  have hlog : Real.logb 2 q ≤ (N : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hN)
  have hqN : q ≤ (2 : ℝ)^N := by
    rw [← Real.rpow_intCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hq).mp hlog
  rw [hR, gmt20NativeUVRadius, zpow_add_one₀ (by norm_num)]
  linarith

/-- Pull back the native weighted limits at a fixed transported width.
Finite periods below the threshold are assigned the zero density. -/
theorem packet8UVYLimitsMeasured_of_nativeCharacterReadout
    (D : AdaptedInfraredCutoffData) (hCharacter : Packet8UVYNativeCharacterReadout D)
    (c : ℝ) (hc : 0 < c) : Packet8UVYLimitsMeasured D c := by
  classical
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hpos : ({s} : Set ℝ) ⊆ Ioi 0 := by simpa using hs
  let w : ({s} : Set ℝ) := ⟨s, mem_singleton s⟩
  let ε : ℝ := 1 / (64 * Real.sqrt 1000)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    have hroot : (Real.sqrt 1000) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ, hκ, γ, hγ, H⟩ := nativeUVC3TopSmoothed_local_iterated_on_compact
    {s} isCompact_singleton hpos ε hε hsmall unit
  let c' := min (c / 2) (2 * κ / Real.sqrt (Real.sqrt 2))
  have hc' : 0 < c' := lt_min (half_pos hc) (by positivity)
  have hcap : c' ≤ 2 * κ / Real.sqrt (Real.sqrt 2) := min_le_right _ _
  let pos (T : ℝ) (hT : 8 ≤ T) : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let W (T : ℝ) (hT : 8 ≤ T) (t : NativeUVC3TopDilation) (j r : ℕ) (χ : Fin 2 → Bool) :=
    letI : Fact (0 < T) := ⟨pos T hT⟩
    nativeUVC3TopSmoothed T s (pos T hT) hs t j r χ
  let weight (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
  choose U V hU hV using H
  let torus (L : ℝ) (χ : Fin 2 → Bool) (r : ℕ) :=
    if hL : 8 ≤ s*L then U χ w (s*L) hL r else 0
  let plane (χ : Fin 2 → Bool) (r : ℕ) := V χ w r
  have hCut (T : ℝ) (hT : 8 ≤ T) (χ : Fin 2 → Bool) (r : ℕ) (η : ℝ≥0∞)
      (hη : 0 < η) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t,
        (∫⁻ y, weight y ∂(W T hT t j r χ - U χ w T hT r).variation) < η := by
    have hη' : 0 < ENNReal.ofReal (γ^r) * η :=
      ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (pow_pos hγ _), hη⟩
    obtain ⟨j₀, hj₀⟩ := hU χ T hT _ hη'
    exact ⟨j₀, fun j hj t => coefficient_lt_of_series_lt γ _ r η (hj₀ j hj w t)⟩
  have hLarge : ∀ᶠ L : ℝ in atTop, 8 ≤ s*L := by
    filter_upwards [eventually_ge_atTop (8 / s)] with L hL
    exact (div_le_iff₀ hs).mp hL |>.trans_eq (mul_comm _ _)
  have hVol (χ : Fin 2 → Bool) (r : ℕ) (R : ℝ) (hR : 0 < R)
      (η : ℝ≥0∞) (hη : 0 < η) : ∀ᶠ L : ℝ in atTop,
      (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) R,
        weight y ∂(torus L χ r - plane χ r).variation) < η := by
    have hη' : 0 < ENNReal.ofReal (γ^r) * η :=
      ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (pow_pos hγ _), hη⟩
    obtain ⟨T₀, hT₀⟩ := hV χ R hR _ hη'
    filter_upwards [hLarge, eventually_ge_atTop (T₀ / s)] with L hL hT
    rw [show torus L χ r = U χ w (s*L) hL r by simp [torus, hL]]
    exact coefficient_lt_of_series_lt γ _ r η
      (hT₀ (s*L) hL ((div_le_iff₀ hs).mp hT |>.trans_eq (mul_comm _ _)) w)
  have hWac (T : ℝ) (hT : 8 ≤ T) (χ : Fin 2 → Bool) (j r : ℕ) :
      (W T hT unit j r χ).variation ≪ (volume : Measure (ℝ × ℝ)) := by
    letI : Fact (0 < T) := ⟨pos T hT⟩
    obtain ⟨f, hf, hfi, hμ⟩ := packet8UV_nativeSmoothed_cellDensity T s (pos T hT) hs
      ((by norm_num : (1 : ℝ) ≤ 8).trans hT) unit j r χ
    change (nativeUVC3TopSmoothed T s (pos T hT) hs unit j r χ).variation ≪ volume
    rw [hμ, packet8UV_liftedTorusDensity_eq_cellDensity T f hf hfi, Measure.variation_withDensityᵥ]
    · exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    · rw [← (referenceUV_squareCellLift_preserving T).map_eq,
        integrable_map_measure
          (hf.comp (referenceUV_toSquareTorus_continuous T).measurable).aestronglyMeasurable
          (referenceUV_squareCellLift_measurable T).aemeasurable]
      simpa [Function.comp_def, referenceUV_squareCellLift_quotient] using hfi
  have hTac (L : ℝ) (χ : Fin 2 → Bool) (r : ℕ) :
      (torus L χ r).variation ≪ (volume : Measure (ℝ × ℝ)) := by
    by_cases hL : 8 ≤ s*L
    · rw [show torus L χ r = U χ w (s*L) hL r by simp [torus, hL]]
      apply packet8UV_variation_absolutelyContinuous_of_tendsto (l := atTop) volume
        (fun j => W (s*L) hL unit j r χ) _ (Eventually.of_forall fun j => hWac _ hL χ j r)
      refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
      obtain ⟨j₀, hj₀⟩ := hCut (s*L) hL χ r η hη
      filter_upwards [eventually_ge_atTop j₀] with j hj
      refine lt_of_le_of_lt ?_ (hj₀ j hj unit)
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono (native_weight_one_le κ hκ.le)
    · simp [torus, hL]
  have hPac (χ : Fin 2 → Bool) (r : ℕ) :
      (plane χ r).variation ≪ (volume : Measure (ℝ × ℝ)) := by
    have hlocal (R : ℝ) (hR : 0 < R) :
        ((plane χ r).restrict (Metric.closedBall 0 R)).variation ≪
          (volume : Measure (ℝ × ℝ)) := by
      let B := Metric.closedBall (0 : ℝ × ℝ) R
      apply packet8UV_variation_absolutelyContinuous_of_tendsto (l := atTop) volume
        (fun L : ℝ => (torus L χ r).restrict B) _
      · exact Eventually.of_forall fun L =>
          (Measure.absolutelyContinuous_of_le
            (VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self)).trans (hTac L χ r)
      · refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
        filter_upwards [hVol χ r R hR η hη] with L hL
        refine lt_of_le_of_lt ?_ hL
        unfold VectorMeasure.etvDist
        change ((_ : VectorMeasure (ℝ × ℝ) ℂ) - _).variation univ ≤ _
        rw [← VectorMeasure.restrict_sub,
          VectorMeasure.variation_restrict Metric.isClosed_closedBall.measurableSet, ← lintegral_one]
        exact lintegral_mono (native_weight_one_le κ hκ.le)
    intro E hE
    have hzero (n : ℕ) : (plane χ r).variation (E ∩ Metric.closedBall 0 ((n : ℝ) + 1)) = 0 := by
      rw [← Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet,
        ← VectorMeasure.variation_restrict Metric.isClosed_closedBall.measurableSet]
      exact hlocal _ (by positivity) hE
    have hcover : E ⊆ ⋃ n : ℕ, E ∩ Metric.closedBall 0 ((n : ℝ) + 1) := by
      intro y hy
      obtain ⟨n, hn⟩ := exists_nat_ge (dist y (0 : ℝ × ℝ))
      exact mem_iUnion.mpr ⟨n, hy, le_trans hn (by linarith)⟩
    exact measure_mono_null hcover (measure_iUnion_null hzero)
  choose fL hfL hiL hμL using fun L χ r => packet8UV_exists_density_of_variation_ac
    volume (torus L χ r) (hTac L χ r)
  choose fP hfP hiP hμP using fun χ r => packet8UV_exists_density_of_variation_ac
    volume (plane χ r) (hPac χ r)
  let species (a b : ℤˣ) : Fin 2 → Bool := ![decide (a = 1), decide (b = 1)]
  let A (r : ℕ) : ℂ := 2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)
  let pull (r : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
    A r * (s : ℂ)^2 * f ((-s) • z)
  have hpull (r : ℕ) (f : ℝ × ℝ → ℂ) (hf : Measurable f) : Measurable (pull r f) :=
    measurable_const.mul (hf.comp (measurable_const_smul _))
  have hback (r : ℕ) (f : ℝ × ℝ → ℂ) (y : ℝ × ℝ) :
      pull r f ((-s⁻¹) • y) = A r * (s : ℂ)^2 * f y := by
    simp [pull, smul_smul, hs.ne']
  let YL (L : ℝ) (a b : ℤˣ) (r : ℕ) :=
    if 8 ≤ s*L then pull r (fL L (species a b) r) else 0
  let Yinf (a b : ℤˣ) (r : ℕ) := pull r (fP (species a b) r)
  refine ⟨c', hc', (min_le_left _ _).trans_lt (half_lt_self hc), YL, Yinf,
    ?_, fun a b r => (hpull r _ (hfP (species a b) r)).aestronglyMeasurable, ?_, ?_⟩
  · intro L a b r
    by_cases hL : 8 ≤ s*L
    · simpa [YL, hL] using (hpull r _ (hfL L (species a b) r)).aestronglyMeasurable
    · simpa only [YL, ite_eq_right hL] using
        (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : ℝ × ℝ → ℂ) volume)
  · intro L hside a b r
    change 8 ≤ s*L at hside
    let χ := species a b
    have hL : 0 < L := pos_of_mul_pos_right (pos (s*L) hside) hs.le
    let B := Metric.closedBall (0 : ℝ × ℝ) (s*L/2)
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hν : (torus L χ r).restrict B = (volume.restrict B).withDensityᵥ (fL L χ r) := by
      rw [← hμL, packet8UV_withDensity_restrict (hiL L χ r) hB]
    have hbound :
        ∀ᶠ N : ℤ in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius N :=
      packet8UV_eventually_admissible D
    refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
    have hscale : ∀ᶠ d in 𝓝 (0 : ℝ≥0∞), (2 * ‖A r‖ₑ) * d < η := by
      have hlim : Tendsto (fun d : ℝ≥0∞ => (2 * ‖A r‖ₑ) * d) (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (a := 2 * ‖A r‖ₑ)
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ≥0∞)) (𝓝 0)) (Or.inr (by finiteness))
      exact (tendsto_order.mp hlim).2 η hη
    obtain ⟨δ, hδ, hscale'⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hscale
    obtain ⟨j₀, hj₀⟩ := hCut (s*L) hside χ r δ hδ
    filter_upwards [hbound, packet8UV_eventually_cutoffDepth_ge D j₀] with N hN hdepth
    obtain ⟨j, θ, h₀, h₁, hd⟩ := packet8UV_exists_cutoffDepth D N hN
    let t := packet8GaussianUVFractionalTopDilation θ h₀ h₁.le
    obtain ⟨f, hf, hfi, hμ, hkernel⟩ :=
      packet8UVYkernel_ae_of_nativeCharacterReadout D hCharacter hL
        ((by norm_num : (1 : ℝ) ≤ 8).trans hside) N j r θ h₀ h₁.le hd a b
    have hdom := packet8UVPairNorm_sub_le_of_nativeDensity D L κ c' hc'.le hcap (A r)
      _ (YL L a b r) f (fL L χ r) hf (hfL L χ r)
      (W (s*L) hside t j r χ) ((torus L χ r).restrict B)
      ⟨hfi, (hiL L χ r).integrableOn, hμ, hν⟩ hkernel
      (Eventually.of_forall fun y => by simpa only [YL, ite_eq_left hside, χ] using hback r (fL L χ r) y)
    have hμB : (W (s*L) hside t j r χ).restrict B = W (s*L) hside t j r χ := by
      have hW := show W (s*L) hside t j r χ = (volume.restrict B).withDensityᵥ f from hμ
      have hfiB : Integrable f (volume.restrict B) := hfi
      rw [hW, packet8UV_withDensity_restrict hfiB hB, Measure.restrict_restrict hB, inter_self]
    have hvar : (W (s*L) hside t j r χ - (torus L χ r).restrict B).variation ≤
        (W (s*L) hside t j r χ - torus L χ r).variation := by
      calc
        _ = ((W (s*L) hside t j r χ - torus L χ r).restrict B).variation := by
          rw [VectorMeasure.restrict_sub, hμB]
        _ ≤ _ := VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self
    apply lt_of_le_of_lt (hdom.trans (mul_le_mul' le_rfl (lintegral_mono' hvar le_rfl)))
    rw [show torus L χ r = U χ w (s*L) hside r by simp [torus, hside]]
    exact hscale' (hj₀ j (hdepth j θ h₁.le hd) t)
  · intro a b r R hR
    let χ := species a b
    let L₀ := 4 * R
    let B := Metric.closedBall (0 : ℝ × ℝ) (s*L₀/2)
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hsubset : {z : ℝ × ℝ | planeNorm z ≤ R} ⊆
        Ico (-(L₀/2)) (L₀/2) ×ˢ Ico (-(L₀/2)) (L₀/2) := by
      intro z hz
      have hx := abs_le.mp ((abs_fst_le_planeNorm z).trans hz)
      have hy := abs_le.mp ((abs_snd_le_planeNorm z).trans hz)
      exact ⟨⟨by dsimp [L₀]; linarith [hx.1], by dsimp [L₀]; linarith [hx.2]⟩,
        ⟨by dsimp [L₀]; linarith [hy.1], by dsimp [L₀]; linarith [hy.2]⟩⟩
    refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim, fun η hη => ?_⟩
    have hscale : ∀ᶠ d in 𝓝 (0 : ℝ≥0∞), (2 * ‖A r‖ₑ) * d < η := by
      have hlim : Tendsto (fun d : ℝ≥0∞ => (2 * ‖A r‖ₑ) * d) (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (a := 2 * ‖A r‖ₑ)
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ≥0∞)) (𝓝 0)) (Or.inr (by finiteness))
      exact (tendsto_order.mp hlim).2 η hη
    obtain ⟨δ, hδ, hscale'⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hscale
    filter_upwards [hLarge, hVol χ r (s*L₀/2) (by dsimp [L₀]; positivity) δ hδ] with L hL hv
    have hdom := packet8UVPairNorm_sub_le_of_nativeDensity D L₀ κ c' hc'.le hcap (A r)
      (YL L a b r) (Yinf a b r) (fL L χ r) (fP χ r) (hfL L χ r) (hfP χ r)
      ((torus L χ r).restrict B) ((plane χ r).restrict B)
      ⟨(hiL L χ r).integrableOn, (hiP χ r).integrableOn,
        by
          rw [← hμL]
          exact packet8UV_withDensity_restrict (hiL L χ r) hB,
        by
          rw [← hμP]
          exact packet8UV_withDensity_restrict (hiP χ r) hB⟩
      (Eventually.of_forall fun y => by simpa [YL, hL, χ] using hback r (fL L χ r) y)
      (Eventually.of_forall fun y => hback r (fP χ r) y)
    rw [← VectorMeasure.restrict_sub, VectorMeasure.variation_restrict hB] at hdom
    exact (lintegral_mono_set hsubset).trans_lt (hdom.trans_lt (hscale' hv))

/-- The majorant and both measured limits hold with one exponent from
the compact-width cutoff estimate. -/
theorem packet8UVYBoundAndLimits_of_nativeCharacterReadout
    (D : AdaptedInfraredCutoffData) (hCharacter : Packet8UVYNativeCharacterReadout D) :
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧
      Packet8UVYBoundAt D c γ C ∧ Packet8UVYLimitsMeasured D c := by
  obtain ⟨c, γ, C, hc, hγ, hC, hB⟩ := packet8UVYBoundAt_of_nativeCharacterReadout D hCharacter
  exact ⟨c, γ, C, hc, hγ, hC, hB, packet8UVYLimitsMeasured_of_nativeCharacterReadout D hCharacter c hc⟩

