-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthFamily
import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
import Mathlib.Tactic

/-! # Moment bounds for the planar ultraviolet coefficients -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem displacement_weight_bound {I : Type*} [Fintype I] [Nonempty I]
    (a b : I) (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    ENNReal.ofReal (1 + ‖x b - x a‖ ^ 2) ≤ referencePlanar_steinerWeight κ x := by
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := Finset.univ_nonempty.image x
  have hD : ‖x b - x a‖ ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ referenceUV_steinerWeight κ X
  unfold referenceUV_steinerWeight
  have hdiam : 0 ≤ Metric.diam (X : Set (ℝ × ℝ)) := Metric.diam_nonneg
  calc
    _ ≤ 1 + Metric.diam (X : Set (ℝ × ℝ)) ^ 2 :=
      add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hD 2) 1
    _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 := by nlinarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (by positivity) (referenceUV_steinerLength_nonneg X hX)))

private theorem displacement_weight_integral_le {I : Type*} [Fintype I] [Nonempty I]
    (a b : I) (κ : ℝ) (hκ : 0 ≤ κ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) :
    (∫⁻ z, ENNReal.ofReal (1 + ‖z‖ ^ 2) ∂(μ.map (fun x => x b - x a)).variation) ≤
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation := by
  have hD : Measurable (fun x : I → ℝ × ℝ => x b - x a) :=
    (measurable_pi_apply b).sub (measurable_pi_apply a)
  have hW : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (1 + ‖z‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))).measurable
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hW hD]
  exact lintegral_mono (displacement_weight_bound a b κ hκ)

private theorem eq_of_cutoff_variation_limits {X : Type*} [MeasurableSpace X]
    (P Q : VectorMeasure X ℂ) (U : ℕ → VectorMeasure X ℂ)
    (hP : Tendsto (fun N => (P - U N).variation univ) atTop (𝓝 0))
    (hQ : Tendsto (fun N => (Q - U N).variation univ) atTop (𝓝 0)) : P = Q := by
  have h (N : ℕ) : (P - Q).variation univ ≤ (P - U N).variation univ + (Q - U N).variation univ := by
    rw [show P - Q = (P - U N) - (Q - U N) by abel, ← Measure.add_apply]
    exact Measure.le_iff'.mp VectorMeasure.variation_sub_le univ
  have hz : (P - Q).variation univ = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [zero_add] using hP.add hQ)
      (Eventually.of_forall h)) bot_le
  exact sub_eq_zero.mp (VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hz))

/-- The actual quadratic planar UV limits have a uniform order-geometric
bound on mass and on their second absolute displacement moments. -/
theorem gmt20UVPlanar_order_moments (w : ℝ) (hw : 0 < w) :
    ∃ γ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ (r : ℕ) (β : Fin 2 → Bool × Bool)
        (A : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ),
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      Tendsto (fun N : ℕ => (A -
        referencePlanar_widthCoefficient (r := r + 1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
        atTop (𝓝 0) →
      Integrable (fun x : ℝ × ℝ => 1 + ‖x‖ ^ 2) (A.map D).variation ∧
      (∫ x : ℝ × ℝ, (1 + ‖x‖ ^ 2) ∂(A.map D).variation) ≤ K / γ ^ (r + 1) := by
  let ε := (64 * Real.sqrt 1000)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp only [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    ring_nf
    exact le_rfl
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_widthEndpointCoefficient_limit w hw ε hε hsmall
  let G := (1 - 3/4 : ℝ≥0∞)⁻¹
  let K₀ := (B + 2 * B * G) * (ENNReal.ofReal ε) ^ 2
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  have hG : G ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
  have h2B : (2 : ℝ≥0∞) * B ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hB
  refine ⟨γ, hγ, K₀.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro r β A D hA
  let U := (ENNReal.ofReal γ ^ (r+1) * ENNReal.ofReal ε⁻¹ ^ 2)⁻¹
  have hγ₀ : ENNReal.ofReal γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
  have hε₀ : ENNReal.ofReal ε⁻¹ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε))
  have hU : U ≠ ⊤ := ENNReal.inv_ne_top.mpr (mul_ne_zero
    (pow_ne_zero _ hγ₀) (pow_ne_zero _ hε₀))
  let V (N : ℕ) := referencePlanar_widthCoefficient (r := r+1) w Fin.elim0 β 0 N (.inl 0)
  have hf : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) := by decide
  obtain ⟨P, hPW, hPC⟩ := H 2 0 hf (r+1) Fin.elim0 β
  have hj : (finSumFinEquiv.symm (⟨0, by decide⟩ : Fin (2 + 0)) : Fin 2 ⊕ Fin 0) = .inl 0 :=
    finSumFinEquiv_symm_apply_castAdd (0 : Fin 2)
  have hPW' : (∫⁻ x, referencePlanar_steinerWeight κ x ∂P.variation) ≤ (B + 2*B*G)*U := by
    simpa only [pow_zero, mul_one] using hPW
  have hPC' (N : ℕ) : (P - V N).variation univ ≤ (2 * B * U * G) * (3/4 : ℝ≥0∞)^N := by
    have hc : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(P - V N).variation) ≤
        (2 * B * U) * (3/4 : ℝ≥0∞)^N * G := by
      have hc := hPC N
      rw [hj] at hc
      simpa only [pow_zero, mul_one] using hc
    rw [mul_right_comm]
    refine le_trans ?_ hc
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ.le)
  have hC : 2 * B * U * G ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top h2B hU) hG
  have hGeo : Tendsto (fun N : ℕ => (2*B*U*G) * (3/4 : ℝ≥0∞)^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hC)
  have hP : Tendsto (fun N => (P - V N).variation univ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeo (fun _ => zero_le) hPC'
  have hAP : A = P := eq_of_cutoff_variation_limits A P V hA hP
  have hM : (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (1 + ‖x‖^2) ∂(A.map D).variation) ≤ (B + 2*B*G)*U := by
    rw [hAP]
    exact (displacement_weight_integral_le (I := Fin 2 ⊕ Fin 0)
      (.inl 0) (.inl 1) κ hκ.le P).trans hPW'
  have hB' : (B + 2*B*G)*U ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top h2B hG⟩) hU
  have hMfin := hM.trans_lt (lt_top_iff_ne_top.mpr hB')
  let f := fun x : ℝ × ℝ => 1 + ‖x‖ ^ 2
  have hfc : Continuous f := continuous_const.add (continuous_norm.pow 2)
  have hf0 (x : ℝ × ℝ) : 0 ≤ f x := by dsimp [f]; positivity
  refine ⟨⟨hfc.aestronglyMeasurable, ?_⟩, ?_⟩
  · change (∫⁻ x, ‖f x‖ₑ ∂(A.map D).variation) < ⊤
    have hNorm (x : ℝ × ℝ) : ‖f x‖ₑ = ENNReal.ofReal (f x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf0 x)]
    simpa only [hNorm] using hMfin
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfc.aestronglyMeasurable]
    refine (ENNReal.toReal_mono hB' hM).trans_eq ?_
    dsimp only [K₀, U]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hγ.le, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)]
    field_simp

end TiltedIsing.Impl.Reference.GMT20Parameters

