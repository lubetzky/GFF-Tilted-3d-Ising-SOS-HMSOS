-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedVolume
import TiltedIsing.Impl.Reference.NativeUVInputC3UniformVolumeLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveLocal
import Mathlib.Tactic

/-! # Full iterated limit of the smoothed quadratic scalar -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem smoothed_unit_empty (w L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) (r : ℕ) (χ : Fin 2 → Bool) :
    nativeUVC3TopSmoothed L w hL hw ⟨1, by norm_num⟩ 0 r χ = 0 := by
  rw [nativeUVC3TopSmoothed_eq_lifted L w hL hw _ 0 r χ hv]
  rw [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega) L w hL hw hv
    0 χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)]
  simp only [map_zero, VectorMeasure.map_zero]

/-- The actual one-Gaussian-smoothed quadratic satisfies the compact UV
statement's order of limits in the weighted norm. The comparison uses
one fixed genuine upper profile for the intermediate plane approximants. -/
theorem nativeUVC3TopSmoothed_local_iterated_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (t : NativeUVC3TopDilation) :
    ∃ κ > 0, ∃ γ > 0, ∀ χ : Fin 2 → Bool,
      NativeUVC3UniformIteratedLimit (Width := K) γ
        (fun _ _ x => ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖))
        (fun x => ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖))
        (fun w top L hL M r =>
          let hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
          letI : Fact (0 < L) := ⟨hp⟩
          nativeUVC3TopSmoothed L w hp (hpos w.property) top M r χ) := by
  classical
  have hinterval : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ K ⊆ Icc a b := by
    by_cases hKn : K.Nonempty
    · obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hKn continuous_id.continuousOn
      obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hKn continuous_id.continuousOn
      exact ⟨a,b,hpos ha,hmin hb,fun w hw => ⟨hmin hw,hmax hw⟩⟩
    · exact ⟨1,1,zero_lt_one,le_rfl,fun w hw => (hKn ⟨w,hw⟩).elim⟩
  obtain ⟨a,b,ha,hab,hset⟩ := hinterval
  obtain ⟨κ,hκ,γ,hγ,A,hA,H⟩ := nativeUVC3TopSmoothedSeries_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨κ,hκ,γ/2,half_pos hγ,?_⟩
  intro χ
  let Side := {L : ℝ // 1 ≤ L}
  let pos (L : Side) : 0 < L.val := zero_lt_one.trans_le L.property
  let W (w : K) (L : Side) (top : NativeUVC3TopDilation) (M r : ℕ) :=
    letI : Fact (0 < L.val) := ⟨pos L⟩
    nativeUVC3TopSmoothed L w (pos L) (hpos w.property) top M r χ
  let weight (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
  have hweight (x : ℝ × ℝ) : 1 ≤ weight x := by
    unfold weight referenceUV_edgeWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
      (Real.one_le_exp (by positivity))
  have hchoose (w : K) (L : Side) :=
    letI : Fact (0 < L.val) := ⟨pos L⟩
    H w w.property L (pos L) L.property χ
  choose U hU using hchoose
  let G := ENNReal.ofReal γ
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hGt : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hradius : ENNReal.ofReal (γ/2) = G/2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  have hTV (r : ℕ) (w : K) (L : Side) (M : ℕ) :
      VectorMeasure.etvDist (W w L t M r) (U w L r) ≤ (G^r)⁻¹*A*θ^M := by
    have hm : G^r*VectorMeasure.etvDist (W w L t M r) (U w L r) ≤
        G^r * ∫⁻ x, weight x ∂(U w L r-W w L t M r).variation := by
      rw [VectorMeasure.etvDist_comm]
      apply mul_le_mul' le_rfl
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono hweight
    have H := mul_le_mul' (le_refl ((G^r)⁻¹)) (hm.trans ((ENNReal.le_tsum r).trans (hU w L t M)))
    rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hG) (ENNReal.pow_ne_top hGt), one_mul] at H
    exact H.trans_eq (by ac_rfl)
  have hV (r : ℕ) : ∃ V : K → VectorMeasure (ℝ × ℝ) ℂ,
      ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
        VectorMeasure.etvDist (U w L r) (V w) ≤ η := by
    let P (w : K) (M : ℕ) := nativeUVC3TopPlaneSmoothed t w M r χ
    have hP (M : ℕ) (η : ℝ≥0∞) (hη : 0 < η) :
        ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
          VectorMeasure.etvDist (P w M) (W w L t M r) ≤ η := by
      obtain ⟨L₀,hL₀⟩ := nativeUVC3TopSmoothed_volume_on_interval ha hab t M r χ η hη
      let lower : Side := ⟨max 1 L₀,le_max_left _ _⟩
      filter_upwards [eventually_ge_atTop lower] with L hL w
      letI : Fact (0 < L.val) := ⟨pos L⟩
      rw [VectorMeasure.etvDist_comm]
      exact (hL₀ L (pos L) ((le_max_right _ _).trans hL) w (hset w.property)).le
    have hB := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero r hG)) hA
    obtain ⟨V,_,hV⟩ := uniform_volume_limit_of_geometric (fun w L M => W w L t M r)
      (fun w L => U w L r) P ((G^r)⁻¹*A) θ hB hθ (hTV r) hP
    exact ⟨V,hV⟩
  choose V hV using hV
  let side (L : ℝ) (hL : 8 ≤ L) : Side := ⟨L,(by norm_num : (1 : ℝ) ≤ 8).trans hL⟩
  refine ⟨fun w L hL => U w (side L hL),fun w r => V r w,?_ ,?_⟩
  · intro L hL η hη
    have hconv : Tendsto (fun N : ℕ => A*θ^N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hA)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hconv.eventually (gt_mem_nhds hη))
    refine ⟨N,fun M hM w top => ?_⟩
    refine ((ENNReal.tsum_le_tsum fun r => ?_).trans (hU w (side L hL) top M)).trans_lt (hN M hM)
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ γ/2)]
    refine mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith)) _) ?_
    rw [← neg_sub, VectorMeasure.variation_neg]
  · intro R hR η hη
    let D := ENNReal.ofReal (referenceUV_edgeWeight κ R)
    have hlocal (μ ν : VectorMeasure (ℝ × ℝ) ℂ) :
        (∫⁻ x in Metric.closedBall 0 R, weight x ∂(μ-ν).variation) ≤
          D*VectorMeasure.etvDist μ ν := by
      refine (setLIntegral_mono' (g := fun _ => D) Metric.isClosed_closedBall.measurableSet fun x hx => ?_).trans ?_
      · have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
        unfold weight D referenceUV_edgeWeight
        apply ENNReal.ofReal_le_ofReal
        gcongr
      · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact mul_le_mul' le_rfl (measure_mono (subset_univ _))
    have habs (w : K) (L : Side) (r : ℕ) (_ : 2 ≤ r) :
        G^r*VectorMeasure.etvDist (U w L r) 0 ≤ A := by
      letI : Fact (0 < L.val) := ⟨pos L⟩
      let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      obtain ⟨_,_,_,_,_,_,hp⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
      have hz : W w L unit 0 r = 0 :=
        smoothed_unit_empty w L (pos L) (hpos w.property) (hp L (pos L) L.property).continuous r χ
      have hterm := (ENNReal.le_tsum r).trans (hU w L unit 0)
      rw [pow_zero, mul_one] at hterm
      refine (mul_le_mul' le_rfl ?_).trans hterm
      rw [show nativeUVC3TopSmoothed L w (pos L) (hpos w.property) unit 0 r χ = 0 from hz]
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono hweight
    have H := weighted_difference_le_of_tails atTop U (fun w r => V r w) G A hG hGt habs hV
      weight (Metric.closedBall 0 R) D ENNReal.ofReal_ne_top hA hlocal η hη
    obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp H
    refine ⟨L₀,fun L hL hL' w => ?_⟩
    simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ γ/2), hradius] using hL₀ (side L hL) hL' w

end TiltedIsing.Impl.Reference
