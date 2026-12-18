-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-! # Transfer of weighted-variation bounds from the torus to the plane

 By Fatou's lemma the planar coefficients satisfy the torus bounds with the same constants. This file
contains the measure-theoretic part of that step, with no reference to the
reference model.

* `referencePlanar_variation_withDensityᵥ_le`: the variation of `ν.withDensityᵥ F`
 is at most `ν.withDensity ‖F‖ₑ`.
* `referencePlanar_variation_map_sub_le`: two pushforwards of densities differ in
 total variation by at most the `L¹(ν)` distance of the densities.
* `referencePlanar_tendsto_lintegral_sub_of_tails`: pointwise convergence, uniform
 bounds on each set of an exhausting family of finite measure, and uniform tails give
 `L¹(ν)` convergence. On the reference model, the sets are the configurations whose
 sites all lie in a fixed ball. The tails are the all-site torus density bound.
* `referencePlanar_lintegral_variation_le_of_tendsto`: a weighted-variation bound
 that holds eventually along a sequence of measures passes to their total-variation
 limit, provided the weights of the sequence eventually dominate the limiting weight
 on each set of an exhausting family on which the limiting weight is bounded.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The variation of a measure with a complex density is at most the measure
with the modulus of the density. For a non-integrable density both sides of
`withDensityᵥ` are handled: Mathlib's `withDensityᵥ` is then `0`. -/
theorem referencePlanar_variation_withDensityᵥ_le (ν : Measure X) (F : X → ℂ) :
    (ν.withDensityᵥ F).variation ≤ ν.withDensity (fun x => ‖F x‖ₑ) := by
  by_cases hF : Integrable F ν
  · refine VectorMeasure.variation_le_of_forall_enorm_le fun E hE => ?_
    rw [withDensityᵥ_apply hF hE, withDensity_apply _ hE]
    exact enorm_integral_le_lintegral_enorm _
  · rw [Measure.withDensityᵥ, dite_eq_right hF, VectorMeasure.variation_zero]
    exact Measure.zero_le _

/-- Two pushforwards of measures with integrable densities differ in total
variation by at most the `L¹` distance of the densities. -/
theorem referencePlanar_variation_map_sub_le (ν : Measure X) {F G : X → ℂ}
    (hF : Integrable F ν) (hG : Integrable G ν) {π : X → Y} (hπ : Measurable π) :
    ((ν.withDensityᵥ F).map π - (ν.withDensityᵥ G).map π).variation univ ≤
      ∫⁻ x, ‖F x - G x‖ₑ ∂ν := by
  have hsub : (ν.withDensityᵥ F).map π - (ν.withDensityᵥ G).map π =
      (ν.withDensityᵥ (F - G)).map π := by
    rw [withDensityᵥ_sub hF hG]
    exact ((VectorMeasure.mapGm (M := ℂ) π).map_sub _ _).symm
  rw [hsub]
  calc
    ((ν.withDensityᵥ (F - G)).map π).variation univ
        ≤ (ν.withDensityᵥ (F - G)).variation.map π univ :=
      VectorMeasure.variation_map_le univ
    _ = (ν.withDensityᵥ (F - G)).variation univ := by
      rw [Measure.map_apply hπ MeasurableSet.univ, preimage_univ]
    _ ≤ ν.withDensity (fun x => ‖(F - G) x‖ₑ) univ :=
      referencePlanar_variation_withDensityᵥ_le ν (F - G) univ
    _ = ∫⁻ x, ‖F x - G x‖ₑ ∂ν := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rfl

/-- **`L¹` convergence from local bounds and uniform tails.** Let `B R` be sets of
finite measure. If `F k → f` almost everywhere, each `F k` is eventually bounded on
`B R` uniformly in `k`, and the tails of `F k` off `B R` are eventually small
uniformly in `k` for suitable `R`, then `F k → f` in `L¹(ν)`. The tail of `f` is
controlled by Fatou's lemma, so no separate integrability of `f` is assumed. -/
theorem referencePlanar_tendsto_lintegral_sub_of_tails (ν : Measure X)
    (F : ℕ → X → ℂ) (f : X → ℂ) (hF : ∀ k, AEStronglyMeasurable (F k) ν)
    (hf : AEStronglyMeasurable f ν) (B : ℕ → Set X) (hB : ∀ R, MeasurableSet (B R))
    (hBfin : ∀ R, ν (B R) ≠ ∞)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k => F k x) atTop (𝓝 (f x)))
    (hloc : ∀ R, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ k in atTop, ∀ x ∈ B R, ‖F k x‖ₑ ≤ K)
    (htail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R, ∀ᶠ k in atTop, ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε) :
    Tendsto (fun k => ∫⁻ x, ‖F k x - f x‖ₑ ∂ν) atTop (𝓝 0) := by
  have hlimE : ∀ᵐ x ∂ν, Tendsto (fun k => ‖F k x‖ₑ) atTop (𝓝 ‖f x‖ₑ) :=
    hlim.mono fun x hx => (continuous_enorm.tendsto _).comp hx
  -- the tail of `f`, by Fatou
  have hftail (R : ℕ) (ε : ℝ≥0∞) (hR : ∀ᶠ k in atTop, ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν ≤ ε) :
      ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν ≤ ε := by
    calc
      ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν
          = ∫⁻ x in (B R)ᶜ, liminf (fun k => ‖F k x‖ₑ) atTop ∂ν := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        exact hlimE.mono fun x hx => hx.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν) atTop :=
        lintegral_liminf_le' fun k => (hF k).enorm.restrict
      _ ≤ ε := liminf_le_of_frequently_le' hR.frequently
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨R, hR⟩ := htail (ε / 3) hε3
  obtain ⟨K, hK, hKev⟩ := hloc R
  have hfloc : ∀ᵐ x ∂ν, x ∈ B R → ‖f x‖ₑ ≤ K := by
    filter_upwards [hlimE] with x hx hxB
    exact le_of_tendsto hx (hKev.mono fun k hk => hk x hxB)
  -- local convergence on `B R` by dominated convergence
  have hdct : Tendsto (fun k => ∫⁻ x in B R, ‖F k x - f x‖ₑ ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in B R, (0 : ℝ≥0∞) ∂ν := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 2 * K)
      (Eventually.of_forall fun k => ((hF k).sub hf).enorm.restrict) ?_ ?_ ?_
    · filter_upwards [hKev] with k hk
      refine (ae_restrict_iff' (hB R)).mpr ?_
      filter_upwards [hfloc] with x hfx hxB
      calc
        ‖F k x - f x‖ₑ ≤ ‖F k x‖ₑ + ‖f x‖ₑ := enorm_sub_le
        _ ≤ K + K := add_le_add (hk x hxB) (hfx hxB)
        _ = 2 * K := (two_mul K).symm
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK) (hBfin R)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hlim] with x hx
      have h := (continuous_enorm.tendsto _).comp (hx.sub_const (f x))
      rw [sub_self, enorm_zero] at h
      exact h
  have hev := (hdct.eventually (ge_mem_nhds hε3)).and hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  have h3 := hftail R (ε / 3) hR
  rw [← lintegral_add_compl _ (hB R)]
  calc
    ∫⁻ x in B R, ‖F k x - f x‖ₑ ∂ν + ∫⁻ x in (B R)ᶜ, ‖F k x - f x‖ₑ ∂ν
        ≤ ε / 3 + (∫⁻ x in (B R)ᶜ, ‖F k x‖ₑ ∂ν + ∫⁻ x in (B R)ᶜ, ‖f x‖ₑ ∂ν) := by
      refine add_le_add h1 ?_
      rw [← lintegral_add_left' (hF k).enorm.restrict]
      exact lintegral_mono fun x => enorm_sub_le
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := add_le_add le_rfl (add_le_add h2 h3)
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Weighted bounds pass to total-variation limits.** Let `μ k → ν` in total
variation. Let `E R` exhaust the target, with the weight `W` bounded on each
`E R`, and let the weights `Wk k` eventually dominate `W` on each `E R`. If
`∫ Wk k d|μ k| ≤ b` eventually, then `∫ W d|ν| ≤ b`. On the reference model
`Wk k` is the torus Steiner weight at side `k`, which equals the planar one on
configurations of diameter small compared with the side. -/
theorem referencePlanar_lintegral_variation_le_of_tendsto
    (μ : ℕ → VectorMeasure Y ℂ) (ν : VectorMeasure Y ℂ)
    (hconv : Tendsto (fun k => (ν - μ k).variation univ) atTop (𝓝 0))
    (W : Y → ℝ≥0∞) (hW : Measurable W) (Wk : ℕ → Y → ℝ≥0∞)
    (E : ℕ → Set Y) (hE : ∀ R, MeasurableSet (E R)) (hmono : Monotone E)
    (hcover : ⋃ R, E R = univ)
    (hbdd : ∀ R, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ y ∈ E R, W y ≤ K)
    (hcmp : ∀ R, ∀ᶠ k in atTop, ∀ y ∈ E R, W y ≤ Wk k y)
    (b : ℝ≥0∞) (hb : ∀ᶠ k in atTop, ∫⁻ y, Wk k y ∂(μ k).variation ≤ b) :
    ∫⁻ y, W y ∂ν.variation ≤ b := by
  have hsup : ∫⁻ y, W y ∂ν.variation = ⨆ R, ∫⁻ y, (E R).indicator W y ∂ν.variation := by
    rw [← lintegral_iSup (fun R => hW.indicator (hE R))
      (fun R R' h y => indicator_le_indicator_of_subset (hmono h) (fun _ => zero_le) y)]
    congr 1
    funext y
    obtain ⟨R, hR⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y : y ∈ ⋃ R, E R)
    refine le_antisymm (le_iSup_of_le R (by rw [indicator_of_mem hR])) (iSup_le fun R' => ?_)
    exact indicator_le_self _ _ y
  rw [hsup]
  refine iSup_le fun R => ?_
  obtain ⟨K, hK, hWK⟩ := hbdd R
  rw [lintegral_indicator (hE R)]
  have hlim : Tendsto (fun k => b + K * (ν - μ k).variation univ) atTop (𝓝 (b + K * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hconv (Or.inr hK))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [hcmp R, hb] with k hk hbk
  have hsplit : ν.variation ≤ (μ k).variation + (ν - μ k).variation := by
    have h := VectorMeasure.variation_add_le (μ := μ k) (ν := ν - μ k)
    rwa [add_sub_cancel] at h
  calc
    ∫⁻ y in E R, W y ∂ν.variation
        ≤ ∫⁻ y in E R, W y ∂((μ k).variation + (ν - μ k).variation) :=
      lintegral_mono' (Measure.restrict_mono le_rfl hsplit) le_rfl
    _ = ∫⁻ y in E R, W y ∂(μ k).variation + ∫⁻ y in E R, W y ∂(ν - μ k).variation := by
      rw [Measure.restrict_add, lintegral_add_measure]
    _ ≤ ∫⁻ y, Wk k y ∂(μ k).variation + K * (ν - μ k).variation univ := by
      refine add_le_add ?_ ?_
      · refine (setLIntegral_mono_ae' (hE R) (ae_of_all _ fun y hy => hk y hy)).trans ?_
        exact setLIntegral_le_lintegral _ _
      · calc
          ∫⁻ y in E R, W y ∂(ν - μ k).variation ≤ ∫⁻ _ in E R, K ∂(ν - μ k).variation :=
            setLIntegral_mono_ae' (hE R) (ae_of_all _ fun y hy => hWK y hy)
          _ = K * (ν - μ k).variation (E R) := setLIntegral_const _ _
          _ ≤ K * (ν - μ k).variation univ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
    _ ≤ b + K * (ν - μ k).variation univ := add_le_add hbk le_rfl

end TiltedIsing.Impl.RG
